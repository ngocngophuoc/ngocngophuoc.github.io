import Berw.FullProfile
import Berw.Tails

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder

namespace Berw

set_option autoImplicit false

/-- Number of ones strictly after the zero-based time `ℓ`, through time `n`.
Natural subtraction is intentional: for `ℓ ≤ n` it is the increment of the
actual full-history count. -/
def futureCount (ℓ n : ℕ) (ω : FullPath) : ℕ :=
  prefixCount n ω - prefixCount ℓ ω

/-- The exponential transform of the actual increment. -/
noncomputable def expFuture (ℓ n : ℕ) (a : ℝ) (ω : FullPath) : ℝ :=
  Real.exp (-a * (futureCount ℓ n ω : ℝ))

/-- The one-step factor with the guaranteed success probability obtained by
replacing `S_{n+1}/(n+1)` by `S_ℓ/D`. -/
noncomputable def transformFactor (p : I) (D ℓ : ℕ) (a : ℝ) (ω : FullPath) : ℝ :=
  1 - ((p : ℝ) * (prefixCount ℓ ω : ℝ) / (D : ℝ)) * (1 - Real.exp (-a))

lemma prefixCount_mono_path {ℓ n : ℕ} (hℓn : ℓ ≤ n) (ω : FullPath) :
    prefixCount ℓ ω ≤ prefixCount n ω := by
  unfold prefixCount
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.2 (fun x hx => Finset.mem_range.2 (by omega)))
  intro i _hi _hnot
  exact Nat.zero_le _

lemma futureCount_self (ℓ : ℕ) (ω : FullPath) : futureCount ℓ ℓ ω = 0 := by
  simp [futureCount]

lemma futureCount_succ {ℓ n : ℕ} (hℓn : ℓ ≤ n) (ω : FullPath) :
    futureCount ℓ (n + 1) ω = futureCount ℓ n ω + stepBit (ω (n + 1)) := by
  rw [futureCount, futureCount, prefixCount_succ]
  have h := prefixCount_mono_path hℓn ω
  omega

lemma expFuture_self (ℓ : ℕ) (a : ℝ) (ω : FullPath) : expFuture ℓ ℓ a ω = 1 := by
  simp [expFuture, futureCount_self]

lemma expFuture_succ {ℓ n : ℕ} (hℓn : ℓ ≤ n) (a : ℝ) (ω : FullPath) :
    expFuture ℓ (n + 1) a ω = expFuture ℓ n a ω *
      Real.exp (-a * (stepBit (ω (n + 1)) : ℝ)) := by
  rw [expFuture, expFuture, futureCount_succ hℓn, Nat.cast_add]
  rw [show -a * ((futureCount ℓ n ω : ℝ) + (stepBit (ω (n + 1)) : ℝ)) =
    (-a * (futureCount ℓ n ω : ℝ)) + (-a * (stepBit (ω (n + 1)) : ℝ)) by ring,
    Real.exp_add]

lemma expFuture_nonneg (ℓ n : ℕ) (a : ℝ) (ω : FullPath) : 0 ≤ expFuture ℓ n a ω :=
  Real.exp_nonneg _

lemma expFuture_le_one {a : ℝ} (ha : 0 ≤ a) (ℓ n : ℕ) (ω : FullPath) :
    expFuture ℓ n a ω ≤ 1 := by
  apply Real.exp_le_one_iff.2
  simpa only [neg_mul] using
    (neg_nonpos.2 (mul_nonneg ha (Nat.cast_nonneg (futureCount ℓ n ω))))

lemma prefixCount_extendPast_frestrictLe_of_le {k n : ℕ} (hkn : k ≤ n) (ω : FullPath) :
    prefixCount k (extendPast n (frestrictLe n ω)) = prefixCount k ω := by
  unfold prefixCount
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j < k + 1 := Finset.mem_range.1 hj
  have hjn : j ≤ n := by omega
  simp [extendPast, frestrictLe_apply, hjn]

lemma stronglyMeasurable_prefixCount_adapted (n : ℕ) :
    StronglyMeasurable[fullFiltration n] (fun ω : FullPath => (prefixCount n ω : ℝ)) := by
  rw [fullFiltration_apply]
  let f : (Π _i : Finset.Iic n, Bool) → ℝ := fun x =>
    (prefixCount n (extendPast n x) : ℝ)
  have hf : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  have hg : Measurable[MeasurableSpace.comap (frestrictLe n) MeasurableSpace.pi]
      (frestrictLe n : FullPath → (Π _i : Finset.Iic n, Bool)) :=
    Measurable.of_comap_le le_rfl
  have heq : (fun ω : FullPath => (prefixCount n ω : ℝ)) =
      f ∘ (frestrictLe n : FullPath → (Π _i : Finset.Iic n, Bool)) := by
    funext ω
    simp [f, prefixCount_extendPast_frestrictLe]
  rw [heq]
  exact (hf.measurable.comp hg).stronglyMeasurable

lemma stronglyMeasurable_futureCount_adapted {ℓ n : ℕ} (hℓn : ℓ ≤ n) :
    StronglyMeasurable[fullFiltration n] (fun ω : FullPath => (futureCount ℓ n ω : ℝ)) := by
  rw [fullFiltration_apply]
  let f : (Π _i : Finset.Iic n, Bool) → ℝ := fun x =>
    (futureCount ℓ n (extendPast n x) : ℝ)
  have hf : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  have hg : Measurable[MeasurableSpace.comap (frestrictLe n) MeasurableSpace.pi]
      (frestrictLe n : FullPath → (Π _i : Finset.Iic n, Bool)) :=
    Measurable.of_comap_le le_rfl
  have heq : (fun ω : FullPath => (futureCount ℓ n ω : ℝ)) =
      f ∘ (frestrictLe n : FullPath → (Π _i : Finset.Iic n, Bool)) := by
    funext ω
    simp only [Function.comp_apply, f, futureCount, prefixCount_extendPast_frestrictLe,
      prefixCount_extendPast_frestrictLe_of_le hℓn]
  rw [heq]
  exact (hf.measurable.comp hg).stronglyMeasurable

lemma stronglyMeasurable_expFuture_adapted {ℓ n : ℕ} (hℓn : ℓ ≤ n) (a : ℝ) :
    StronglyMeasurable[fullFiltration n] (expFuture ℓ n a) := by
  apply Real.continuous_exp.comp_stronglyMeasurable
  exact (stronglyMeasurable_futureCount_adapted hℓn).const_mul (-a)

lemma integrable_of_stronglyMeasurable_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C) : Integrable f μ := by
  exact MemLp.integrable (q := 1) le_rfl (MemLp.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall hC))

lemma integrable_expFuture (p : I) {a : ℝ} (ha : 0 ≤ a) {ℓ n : ℕ}
    (hℓn : ℓ ≤ n) : Integrable (expFuture ℓ n a) (fullMeasure p) := by
  apply integrable_of_stronglyMeasurable_bound
    (stronglyMeasurable_expFuture_adapted hℓn a |>.mono (fullFiltration.le n))
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (expFuture_nonneg ℓ n a ω)]
  exact expFuture_le_one ha ℓ n ω

lemma integrable_exp_neg_stepBit (p : I) (a : ℝ) (n : ℕ) :
    Integrable (fun ω : FullPath => Real.exp (-a * (stepBit (ω (n + 1)) : ℝ)))
      (fullMeasure p) := by
  have hm : StronglyMeasurable
      (fun ω : FullPath => Real.exp (-a * (stepBit (ω (n + 1)) : ℝ))) := by
    apply Real.continuous_exp.comp_stronglyMeasurable
    exact ((measurable_stepBit_eval (n + 1)).stronglyMeasurable.const_mul (-a))
  apply integrable_of_stronglyMeasurable_bound hm (C := 1 + Real.exp (-a))
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  cases ω (n + 1) with
  | false => simpa [stepBit] using Real.exp_nonneg (-a)
  | true => simp [stepBit]

lemma stronglyMeasurable_exp_neg_stepBit (a : ℝ) (n : ℕ) :
    StronglyMeasurable (fun ω : FullPath => Real.exp (-a * (stepBit (ω (n + 1)) : ℝ))) := by
  apply Real.continuous_exp.comp_stronglyMeasurable
  exact (measurable_stepBit_eval (n + 1)).stronglyMeasurable.const_mul (-a)

lemma exp_neg_stepBit_le_one {a : ℝ} (ha : 0 ≤ a) (b : Bool) :
    Real.exp (-a * (stepBit b : ℝ)) ≤ 1 := by
  apply Real.exp_le_one_iff.2
  simpa only [neg_mul] using
    (neg_nonpos.2 (mul_nonneg ha (Nat.cast_nonneg (stepBit b))))

/-- Exact one-step exponential transform of the genuine full-history BERW. -/
lemma condExp_exp_neg_stepBit (p : I) (a : ℝ) (n : ℕ) :
    (fullMeasure p)[fun ω => Real.exp (-a * (stepBit (ω (n + 1)) : ℝ)) |
      fullFiltration n] =ᵐ[fullMeasure p]
      fun ω => 1 - ((p : ℝ) * ((prefixCount n ω : ℝ) / (n + 1 : ℝ))) *
        (1 - Real.exp (-a)) := by
  have hcond := ProbabilityTheory.condExp_ae_eq_integral_condDistrib
    (α := FullPath) (β := Π i : Finset.Iic n, Bool) (Ω := Bool)
    (μ := fullMeasure p) (X := frestrictLe n) (Y := fun ω : FullPath => ω (n + 1))
    (f := fun b : Bool => Real.exp (-a * (stepBit b : ℝ)))
    (measurable_past n) (measurable_pi_apply _).aemeasurable
    (measurable_of_countable _).stronglyMeasurable (integrable_exp_neg_stepBit p a n)
  rw [← fullFiltration_apply] at hcond
  filter_upwards [hcond, condDistrib_fullMeasure p n] with ω hω hkernel
  rw [hω, hkernel]
  change (∫ b, Real.exp (-a * (stepBit b : ℝ))
    ∂Ber(true, false, historySuccess p n (frestrictLe n ω))) = _
  rw [ProbabilityTheory.integral_bernoulliMeasure, historySuccess_frestrictLe]
  simp only [stepBit, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_zero,
    mul_one, mul_zero, Real.exp_zero, smul_eq_mul]
  ring


lemma stronglyMeasurable_transformFactor (p : I) (D ℓ : ℕ) (a : ℝ) :
    StronglyMeasurable[fullFiltration ℓ] (transformFactor p D ℓ a) := by
  have hS := (stronglyMeasurable_prefixCount_adapted ℓ).measurable
  apply Measurable.stronglyMeasurable
  unfold transformFactor
  fun_prop

lemma transformFactor_mem_Icc (p : I) {D ℓ : ℕ} (hD : ℓ + 1 ≤ D)
    {a : ℝ} (ha : 0 ≤ a) (ω : FullPath) : transformFactor p D ℓ a ω ∈ Set.Icc 0 1 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hp₀ : (0 : ℝ) ≤ p := p.2.1
  have hp₁ : (p : ℝ) ≤ 1 := p.2.2
  have hcount : (prefixCount ℓ ω : ℝ) ≤ D := by
    have h₁ := prefixCount_le ℓ ω
    exact_mod_cast (h₁.trans hD)
  have hq₀ : 0 ≤ (p : ℝ) * (prefixCount ℓ ω : ℝ) / (D : ℝ) := by positivity
  have hpS : (p : ℝ) * (prefixCount ℓ ω : ℝ) ≤ D := by
    calc
      (p : ℝ) * (prefixCount ℓ ω : ℝ) ≤ 1 * (prefixCount ℓ ω : ℝ) :=
        mul_le_mul_of_nonneg_right hp₁ (Nat.cast_nonneg _)
      _ ≤ D := by simpa using hcount
  have hq₁ : (p : ℝ) * (prefixCount ℓ ω : ℝ) / (D : ℝ) ≤ 1 :=
    (div_le_one hDpos).2 hpS
  have hr₀ : 0 ≤ 1 - Real.exp (-a) := by
    have h := Real.exp_le_one_iff.2 (neg_nonpos.2 ha)
    linarith
  have hr₁ : 1 - Real.exp (-a) ≤ 1 := by linarith [Real.exp_pos (-a)]
  have hqr₀ : 0 ≤ (p : ℝ) * (prefixCount ℓ ω : ℝ) / (D : ℝ) *
      (1 - Real.exp (-a)) := mul_nonneg hq₀ hr₀
  have hqr : (p : ℝ) * (prefixCount ℓ ω : ℝ) / (D : ℝ) * (1 - Real.exp (-a)) ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hq₁ hr₁ hr₀ zero_le_one
      _ = 1 := one_mul 1
  constructor <;> dsimp [transformFactor] <;> linarith

lemma integrable_expFuture_mul_expStep (p : I) {a : ℝ} (ha : 0 ≤ a)
    {ℓ n : ℕ} (hℓn : ℓ ≤ n) :
    Integrable (fun ω => expFuture ℓ n a ω *
      Real.exp (-a * (stepBit (ω (n + 1)) : ℝ))) (fullMeasure p) := by
  have hm := ((stronglyMeasurable_expFuture_adapted hℓn a).mono
    (fullFiltration.le n)).mul (stronglyMeasurable_exp_neg_stepBit a n)
  apply integrable_of_stronglyMeasurable_bound hm (C := 1)
  intro ω
  change ‖expFuture ℓ n a ω * Real.exp (-a * (stepBit (ω (n + 1)) : ℝ))‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (expFuture_nonneg _ _ _ _)
    (Real.exp_nonneg _))]
  calc
    expFuture ℓ n a ω * Real.exp (-a * (stepBit (ω (n + 1)) : ℝ)) ≤ 1 * 1 :=
      mul_le_mul (expFuture_le_one ha ℓ n ω) (exp_neg_stepBit_le_one ha _)
        (Real.exp_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma integrable_expFuture_mul_transformFactor (p : I) {a : ℝ} (ha : 0 ≤ a)
    {D ℓ n : ℕ} (hD : ℓ + 1 ≤ D) (hℓn : ℓ ≤ n) :
    Integrable (fun ω => expFuture ℓ n a ω * transformFactor p D ℓ a ω)
      (fullMeasure p) := by
  have hm := ((stronglyMeasurable_expFuture_adapted hℓn a).mono
    (fullFiltration.le n)).mul ((stronglyMeasurable_transformFactor p D ℓ a).mono
      (fullFiltration.le ℓ))
  apply integrable_of_stronglyMeasurable_bound hm (C := 1)
  intro ω
  obtain ⟨hf₀, hf₁⟩ := transformFactor_mem_Icc p hD ha ω
  change ‖expFuture ℓ n a ω * transformFactor p D ℓ a ω‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (expFuture_nonneg _ _ _ _) hf₀)]
  calc
    expFuture ℓ n a ω * transformFactor p D ℓ a ω ≤ 1 * 1 :=
      mul_le_mul (expFuture_le_one ha ℓ n ω) hf₁ hf₀ zero_le_one
    _ = 1 := one_mul 1

lemma guaranteedSuccess_le_actual (p : I) {D ℓ n : ℕ}
    (hℓn : ℓ ≤ n) (hnD : n + 1 ≤ D) (ω : FullPath) :
    (p : ℝ) * (prefixCount ℓ ω : ℝ) / (D : ℝ) ≤
      (p : ℝ) * ((prefixCount n ω : ℝ) / (n + 1 : ℝ)) := by
  have hDpos : (0 : ℝ) < n + 1 := by positivity
  have hnum : (p : ℝ) * (prefixCount ℓ ω : ℝ) ≤
      (p : ℝ) * (prefixCount n ω : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ p.2.1
    exact_mod_cast prefixCount_mono_path hℓn ω
  have hden : (n + 1 : ℝ) ≤ D := by exact_mod_cast hnD
  have hrhs : (p : ℝ) * ((prefixCount n ω : ℝ) / (n + 1 : ℝ)) =
      ((p : ℝ) * (prefixCount n ω : ℝ)) / (n + 1 : ℝ) := by ring
  rw [hrhs]
  exact div_le_div₀ (mul_nonneg p.2.1 (Nat.cast_nonneg _)) hnum hDpos hden

/-- One additional actual BERW step multiplies the conditional transform by
at most the guaranteed-success factor. -/
lemma condExp_expFuture_succ_le (p : I) {a : ℝ} (ha : 0 ≤ a)
    {D ℓ n : ℕ} (hℓn : ℓ ≤ n) (hnD : n + 1 ≤ D) :
    (fullMeasure p)[expFuture ℓ (n + 1) a | fullFiltration n] ≤ᵐ[fullMeasure p]
      fun ω => expFuture ℓ n a ω * transformFactor p D ℓ a ω := by
  have hdecomp :
      (fullMeasure p)[expFuture ℓ (n + 1) a | fullFiltration n] =ᵐ[fullMeasure p]
        (fullMeasure p)[fun ω => expFuture ℓ n a ω *
          Real.exp (-a * (stepBit (ω (n + 1)) : ℝ)) | fullFiltration n] := by
    apply condExp_congr_ae
    exact Eventually.of_forall (fun ω => expFuture_succ hℓn a ω)
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (μ := fullMeasure p) (m := fullFiltration n)
    (stronglyMeasurable_expFuture_adapted hℓn a)
    (integrable_expFuture_mul_expStep p ha hℓn) (integrable_exp_neg_stepBit p a n)
  have hstep := condExp_exp_neg_stepBit p a n
  filter_upwards [hdecomp, hpull, hstep] with ω hω hpullω hstepω
  simp only [Pi.mul_apply] at hpullω
  rw [hω]
  change (fullMeasure p)[expFuture ℓ n a *
    (fun ω => Real.exp (-a * (stepBit (ω (n + 1)) : ℝ))) | fullFiltration n] ω ≤ _
  rw [hpullω, hstepω]
  apply mul_le_mul_of_nonneg_left _ (expFuture_nonneg ℓ n a ω)
  apply one_sub_mul_le_one_sub_of_le
    (guaranteedSuccess_le_actual p hℓn hnD ω)
  have h := Real.exp_le_one_iff.2 (neg_nonpos.2 ha)
  linarith


/-- Iterated conditional-expectation bound for any actual full-history
increment whose last index is at most `D`. -/
lemma condExp_expFuture_le_pow_aux (p : I) {a : ℝ} (ha : 0 ≤ a) (D ℓ : ℕ) :
    ∀ k : ℕ, ℓ + k ≤ D →
      (fullMeasure p)[expFuture ℓ (ℓ + k) a | fullFiltration ℓ] ≤ᵐ[fullMeasure p]
        fun ω => transformFactor p D ℓ a ω ^ k := by
  intro k
  induction k with
  | zero =>
      intro _hk
      have hc : (fullMeasure p)[expFuture ℓ (ℓ + 0) a | fullFiltration ℓ] =ᵐ[fullMeasure p]
          fun _ω => (1 : ℝ) := by
        have hfun : expFuture ℓ (ℓ + 0) a = fun _ω => (1 : ℝ) := by
          funext ω
          simp [expFuture_self]
        rw [hfun, condExp_const (fullFiltration.le ℓ)]
      filter_upwards [hc] with ω hω
      simpa using hω.le
  | succ k ih =>
      intro hk
      have hk' : ℓ + k ≤ D := by omega
      have hℓn : ℓ ≤ ℓ + k := by omega
      have hnD : (ℓ + k) + 1 ≤ D := by omega
      have hD : ℓ + 1 ≤ D := by omega
      have ih' := ih hk'
      have htower := fullFiltration.condExp_condExp
        (μ := fullMeasure p) (expFuture ℓ ((ℓ + k) + 1) a) hℓn
      have hinner := condExp_expFuture_succ_le p ha hℓn hnD
      have hmono := condExp_mono (μ := fullMeasure p) (m := fullFiltration ℓ)
        integrable_condExp (integrable_expFuture_mul_transformFactor p ha hD hℓn) hinner
      have hpull := condExp_mul_of_stronglyMeasurable_right
        (μ := fullMeasure p) (m := fullFiltration ℓ)
        (stronglyMeasurable_transformFactor p D ℓ a)
        (integrable_expFuture_mul_transformFactor p ha hD hℓn)
        (integrable_expFuture p ha hℓn)
      rw [show ℓ + (k + 1) = (ℓ + k) + 1 by omega]
      filter_upwards [htower, hmono, hpull, ih'] with ω htowerω hmonoω hpullω ihω
      simp only [Pi.mul_apply] at hpullω
      have hf₀ := (transformFactor_mem_Icc p hD ha ω).1
      calc
        (fullMeasure p)[expFuture ℓ ((ℓ + k) + 1) a | fullFiltration ℓ] ω =
            (fullMeasure p)[(fullMeasure p)[expFuture ℓ ((ℓ + k) + 1) a |
              fullFiltration (ℓ + k)] | fullFiltration ℓ] ω := htowerω.symm
        _ ≤ (fullMeasure p)[fun ξ => expFuture ℓ (ℓ + k) a ξ *
            transformFactor p D ℓ a ξ | fullFiltration ℓ] ω := hmonoω
        _ = (fullMeasure p)[expFuture ℓ (ℓ + k) a | fullFiltration ℓ] ω *
            transformFactor p D ℓ a ω := hpullω
        _ ≤ transformFactor p D ℓ a ω ^ k * transformFactor p D ℓ a ω :=
          mul_le_mul_of_nonneg_right ihω hf₀
        _ = transformFactor p D ℓ a ω ^ (k + 1) := (pow_succ _ _).symm

/-- The R18 finite-product estimate on the actual process, conditional on
`F_ℓ`. The exponent is natural subtraction, exactly `n-ℓ`. -/
lemma condExp_expFuture_le_pow (p : I) {a : ℝ} (ha : 0 ≤ a)
    {D ℓ n : ℕ} (hℓn : ℓ ≤ n) (hnD : n ≤ D) :
    (fullMeasure p)[expFuture ℓ n a | fullFiltration ℓ] ≤ᵐ[fullMeasure p]
      fun ω => transformFactor p D ℓ a ω ^ (n - ℓ) := by
  have h := condExp_expFuture_le_pow_aux p ha D ℓ (n - ℓ) (by omega)
  simpa only [Nat.add_sub_of_le hℓn] using h


lemma guaranteedRate_mem_Icc (p : I) {D ℓ : ℕ} (hD : ℓ + 1 ≤ D) (ω : FullPath) :
    (p : ℝ) * (prefixCount ℓ ω : ℝ) / (D : ℝ) ∈ Set.Icc 0 1 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hp₁ : (p : ℝ) ≤ 1 := p.2.2
  have hcount : (prefixCount ℓ ω : ℝ) ≤ D := by
    exact_mod_cast ((prefixCount_le ℓ ω).trans hD)
  constructor
  · exact div_nonneg (mul_nonneg p.2.1 (Nat.cast_nonneg _)) hDpos.le
  · apply (div_le_one hDpos).2
    calc
      (p : ℝ) * (prefixCount ℓ ω : ℝ) ≤ 1 * (prefixCount ℓ ω : ℝ) :=
        mul_le_mul_of_nonneg_right hp₁ (Nat.cast_nonneg _)
      _ ≤ D := by simpa using hcount

/-- R18's iterated conditional-expectation estimate, after the chord and
`1-x ≤ exp(-x)` scalar bounds, on the actual full-history process. -/
lemma condExp_expFuture_le_exp_neg (p : I) {c u : ℝ}
    (hc : 0 ≤ c) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    {D ℓ n : ℕ} (hD : ℓ + 1 ≤ D) (hℓn : ℓ ≤ n) (hnD : n ≤ D) :
    (fullMeasure p)[expFuture ℓ n (c * u) | fullFiltration ℓ] ≤ᵐ[fullMeasure p]
      fun ω => Real.exp (-(n - ℓ : ℕ) *
        ((p : ℝ) * (prefixCount ℓ ω : ℝ) / (D : ℝ)) * u * (1 - Real.exp (-c))) := by
  have hpow := condExp_expFuture_le_pow p (mul_nonneg hc hu₀) hℓn hnD
  filter_upwards [hpow] with ω hω
  obtain ⟨hρ₀, hρ₁⟩ := guaranteedRate_mem_Icc p hD ω
  exact hω.trans (one_sub_exp_factor_pow_le_exp_neg hρ₀ hρ₁ hc hu₀ hu₁ (n - ℓ))

/-- **Actual-process R18 increment transform in manuscript coordinates.**
`fullCountAt N = S_N` and the first `L` bits generate `fullFiltration (L-1)`.
The bound is conditional and no switched-window coupling is assumed. -/
lemma condExp_fullCount_increment_le_exp_neg (p : I) {c u : ℝ}
    (hc : 0 ≤ c) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    {L N : ℕ} (hL : 1 ≤ L) (hLN : L ≤ N) :
    (fullMeasure p)[fun ω => Real.exp (-(c * u) *
      ((fullCountAt N ω - fullCountAt L ω : ℕ) : ℝ)) | fullFiltration (L - 1)]
      ≤ᵐ[fullMeasure p] fun ω => Real.exp (-(N - L : ℕ) *
        ((p : ℝ) * (fullCountAt L ω : ℝ) / (N : ℝ)) * u * (1 - Real.exp (-c))) := by
  by_cases hEq : L = N
  · subst L
    have hcst : (fullMeasure p)[fun ω => Real.exp (-(c * u) *
        ((fullCountAt N ω - fullCountAt N ω : ℕ) : ℝ)) | fullFiltration (N - 1)]
        =ᵐ[fullMeasure p] fun _ω => (1 : ℝ) := by
      have hfun : (fun ω : FullPath => Real.exp (-(c * u) *
        ((fullCountAt N ω - fullCountAt N ω : ℕ) : ℝ))) = fun _ω => (1 : ℝ) := by
        funext ω
        simp
      rw [hfun, condExp_const (fullFiltration.le (N - 1))]
    filter_upwards [hcst] with ω hω
    simpa using hω.le
  · have hlt : L < N := lt_of_le_of_ne hLN hEq
    have hN : 1 ≤ N := by omega
    have hmain := condExp_expFuture_le_exp_neg p hc hu₀ hu₁
      (D := N) (ℓ := L - 1) (n := N - 1) (by omega) (by omega) (by omega)
    have hcountL : ∀ ω : FullPath, fullCountAt L ω = prefixCount (L - 1) ω := by
      intro ω
      simpa only [Nat.sub_add_cancel hL] using fullCountAt_succ (L - 1) ω
    have hcountN : ∀ ω : FullPath, fullCountAt N ω = prefixCount (N - 1) ω := by
      intro ω
      simpa only [Nat.sub_add_cancel hN] using fullCountAt_succ (N - 1) ω
    have hidx : N - 1 - (L - 1) = N - L := by omega
    change (fullMeasure p)[fun ω => Real.exp (-(c * u) *
      ((prefixCount (N - 1) ω - prefixCount (L - 1) ω : ℕ) : ℝ)) |
      fullFiltration (L - 1)] ≤ᵐ[fullMeasure p] fun ω => Real.exp (-(N - 1 - (L - 1) : ℕ) *
        ((p : ℝ) * (prefixCount (L - 1) ω : ℝ) / (N : ℝ)) * u *
          (1 - Real.exp (-c))) at hmain
    simpa only [← hcountL, ← hcountN, hidx] using hmain


lemma fullCountAt_pos_ae (p : I) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂fullMeasure p, 1 ≤ fullCountAt N ω := by
  filter_upwards [prefixCount_pos_ae p (N - 1)] with ω hω
  have hc := fullCountAt_succ (N - 1) ω
  rw [Nat.sub_add_cancel hN] at hc
  rwa [hc]

lemma fullCount_rpow_eq_prefixRpow_mul (p : I) (t : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (ω : FullPath) :
    (fullCountAt N ω : ℝ) ^ t = prefixRpow p t (N - 1) ω *
      (((N : ℝ) ^ (p : ℝ)) ^ t) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNp : (0 : ℝ) < (N : ℝ) ^ (p : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hNpt : (0 : ℝ) < ((N : ℝ) ^ (p : ℝ)) ^ t := Real.rpow_pos_of_pos hNp _
  have hc := fullCountAt_succ (N - 1) ω
  rw [Nat.sub_add_cancel hN] at hc
  rw [hc]
  simp only [prefixRpow, Nat.sub_add_cancel hN]
  rw [Real.div_rpow (Nat.cast_nonneg _) hNp.le t]
  field_simp [ne_of_gt hNpt]

lemma integrable_fullCount_rpow {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℝ} (ht : -1 < t) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ω => (fullCountAt N ω : ℝ) ^ t) (fullMeasure p) := by
  obtain ⟨K, _hK, hInt, _⟩ := exists_prefixRpow_integral_bound hp₀ hp₁ ht
  apply ((hInt (N - 1)).mul_const (((N : ℝ) ^ (p : ℝ)) ^ t)).congr
  filter_upwards with ω
  exact (fullCount_rpow_eq_prefixRpow_mul p t hN ω).symm

/-- The positive deterministic rate multiplying `S_L` in the actual R18
increment bound. -/
noncomputable def R18Rate (p : I) (c u : ℝ) (L N : ℕ) : ℝ :=
  (N - L : ℕ) * ((p : ℝ) / (N : ℝ)) * u * (1 - Real.exp (-c))

lemma R18Rate_pos {p : I} (hp₀ : 0 < (p : ℝ)) {c u : ℝ}
    (hc : 0 < c) (hu : 0 < u) {L N : ℕ} (hLN : L < N) :
    0 < R18Rate p c u L N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNL : (0 : ℝ) < (N - L : ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hLN)
  have hr : 0 < 1 - Real.exp (-c) := by
    have hexp : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  unfold R18Rate
  exact mul_pos (mul_pos (mul_pos hNL (div_pos hp₀ hN)) hu) hr

/-- Integrated R18 estimate for the actual full-history increments. The
negative-moment integral on the right is finite by
`integrable_fullCount_rpow`; no negative-moment hypothesis is added here. -/
lemma integral_exp_fullCount_increment_le {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {θ c u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hc : 0 < c) (hu₀ : 0 < u) (hu₁ : u ≤ 1)
    {L N : ℕ} (hL : 1 ≤ L) (hLN : L < N) :
    (∫ ω, Real.exp (-(c * u) *
      ((fullCountAt N ω - fullCountAt L ω : ℕ) : ℝ)) ∂fullMeasure p) ≤
    (θ ^ θ * Real.exp (-θ)) * (R18Rate p c u L N) ^ (-θ) *
      ∫ ω, (fullCountAt L ω : ℝ) ^ (-θ) ∂fullMeasure p := by
  let A : ℝ := R18Rate p c u L N
  let C : ℝ := θ ^ θ * Real.exp (-θ)
  have hA : 0 < A := R18Rate_pos hp₀ hc hu₀ hLN
  have hcond := condExp_fullCount_increment_le_exp_neg p hc.le hu₀.le hu₁ hL hLN.le
  have hpoint : (fullMeasure p)[fun ω => Real.exp (-(c * u) *
      ((fullCountAt N ω - fullCountAt L ω : ℕ) : ℝ)) | fullFiltration (L - 1)]
      ≤ᵐ[fullMeasure p] fun ω => C * A ^ (-θ) * (fullCountAt L ω : ℝ) ^ (-θ) := by
    filter_upwards [hcond, fullCountAt_pos_ae p hL] with ω hω hS
    have hSpos : (0 : ℝ) < fullCountAt L ω := by exact_mod_cast hS
    have hexponent : -(N - L : ℕ) *
        ((p : ℝ) * (fullCountAt L ω : ℝ) / (N : ℝ)) * u * (1 - Real.exp (-c)) =
        -(A * (fullCountAt L ω : ℝ)) := by
      dsimp [A, R18Rate]
      ring
    calc
      (fullMeasure p)[fun ξ => Real.exp (-(c * u) *
        ((fullCountAt N ξ - fullCountAt L ξ : ℕ) : ℝ)) | fullFiltration (L - 1)] ω ≤
          Real.exp (-(N - L : ℕ) *
            ((p : ℝ) * (fullCountAt L ω : ℝ) / (N : ℝ)) * u *
              (1 - Real.exp (-c))) := hω
      _ = Real.exp (-(A * (fullCountAt L ω : ℝ))) := by rw [hexponent]
      _ ≤ C * (A * (fullCountAt L ω : ℝ)) ^ (-θ) :=
        exp_neg_le_mul_rpow_neg hθ₀ (mul_pos hA hSpos)
      _ = C * A ^ (-θ) * (fullCountAt L ω : ℝ) ^ (-θ) := by
        rw [Real.mul_rpow hA.le hSpos.le]
        ring
  have hint : Integrable (fun ω => C * A ^ (-θ) * (fullCountAt L ω : ℝ) ^ (-θ))
      (fullMeasure p) :=
    (integrable_fullCount_rpow hp₀ hp₁ (by linarith) hL).const_mul (C * A ^ (-θ))
  calc
    (∫ ω, Real.exp (-(c * u) *
      ((fullCountAt N ω - fullCountAt L ω : ℕ) : ℝ)) ∂fullMeasure p) =
        ∫ ω, (fullMeasure p)[fun ξ => Real.exp (-(c * u) *
          ((fullCountAt N ξ - fullCountAt L ξ : ℕ) : ℝ)) |
          fullFiltration (L - 1)] ω ∂fullMeasure p := by
      rw [integral_condExp (fullFiltration.le (L - 1))]
    _ ≤ ∫ ω, C * A ^ (-θ) * (fullCountAt L ω : ℝ) ^ (-θ) ∂fullMeasure p :=
      integral_mono_ae integrable_condExp hint hpoint
    _ = (θ ^ θ * Real.exp (-θ)) * (R18Rate p c u L N) ^ (-θ) *
        ∫ ω, (fullCountAt L ω : ℝ) ^ (-θ) ∂fullMeasure p := by
      rw [integral_const_mul]


/-- Uniform actual-process R18 increment bound. The constant depends only on
`p` and `θ`; all rate, time, and window parameters remain explicit. -/
lemma exists_uniform_R18_increment_bound {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c u : ℝ}, 0 < c → 0 < u → u ≤ 1 →
      ∀ {L N : ℕ}, 1 ≤ L → L < N →
        (∫ ω, Real.exp (-(c * u) *
          ((fullCountAt N ω - fullCountAt L ω : ℕ) : ℝ)) ∂fullMeasure p) ≤
        K * (R18Rate p c u L N) ^ (-θ) * (((L : ℝ) ^ (p : ℝ)) ^ (-θ)) := by
  obtain ⟨K, hK, hInt, hbound⟩ :=
    exists_prefixRpow_integral_bound hp₀ hp₁ (t := -θ) (by linarith)
  let C : ℝ := θ ^ θ * Real.exp (-θ)
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hθ₀.le _) (Real.exp_nonneg _)
  refine ⟨C * K, mul_nonneg hC hK, ?_⟩
  intro c u hc hu₀ hu₁ L N hL hLN
  let B : ℝ := ((L : ℝ) ^ (p : ℝ)) ^ (-θ)
  have hB : 0 < B := by
    apply Real.rpow_pos_of_pos
    apply Real.rpow_pos_of_pos
    exact_mod_cast (by omega : 0 < L)
  have hmoment : (∫ ω, (fullCountAt L ω : ℝ) ^ (-θ) ∂fullMeasure p) ≤ K * B := by
    have heq : (∫ ω, (fullCountAt L ω : ℝ) ^ (-θ) ∂fullMeasure p) =
        (∫ ω, prefixRpow p (-θ) (L - 1) ω ∂fullMeasure p) * B := by
      calc
        (∫ ω, (fullCountAt L ω : ℝ) ^ (-θ) ∂fullMeasure p) =
            ∫ ω, prefixRpow p (-θ) (L - 1) ω * B ∂fullMeasure p := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun ω => fullCount_rpow_eq_prefixRpow_mul p (-θ) hL ω)
        _ = (∫ ω, prefixRpow p (-θ) (L - 1) ω ∂fullMeasure p) * B := by
          rw [integral_mul_const]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hbound (L - 1)) hB.le
  have hmain := integral_exp_fullCount_increment_le hp₀ hp₁ hθ₀ hθ₁ hc hu₀ hu₁ hL hLN
  have hA : 0 ≤ (R18Rate p c u L N) ^ (-θ) := Real.rpow_nonneg
    (R18Rate_pos hp₀ hc hu₀ hLN).le _
  calc
    (∫ ω, Real.exp (-(c * u) *
      ((fullCountAt N ω - fullCountAt L ω : ℕ) : ℝ)) ∂fullMeasure p) ≤
        C * (R18Rate p c u L N) ^ (-θ) *
          ∫ ω, (fullCountAt L ω : ℝ) ^ (-θ) ∂fullMeasure p := hmain
    _ ≤ C * (R18Rate p c u L N) ^ (-θ) * (K * B) :=
      mul_le_mul_of_nonneg_left hmoment (mul_nonneg hC hA)
    _ = (C * K) * (R18Rate p c u L N) ^ (-θ) *
        (((L : ℝ) ^ (p : ℝ)) ^ (-θ)) := by
      dsimp [B]
      ring

end Berw
