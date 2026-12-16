import Mathlib

set_option autoImplicit false

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The exponential-moment estimate behind R19.  The only probabilistic input is
exactly the two-sided exponential tail bound of Lemma 5.3, written for the law
of `X` under the probability measure `μ`. -/
lemma integrable_and_integral_exp_abs_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {C θ a : ℝ}
    (hC : 0 ≤ C) (_hθ : 0 < θ) (ha₀ : 0 ≤ a) (haθ : a < θ)
    (htail : ∀ x : ℝ, 0 ≤ x →
      μ {ω | x < |X ω|} ≤ ENNReal.ofReal (C * Real.exp (-θ * x))) :
    Integrable (fun ω => Real.exp (a * |X ω|)) μ ∧
      (∫ ω, Real.exp (a * |X ω|) ∂μ) ≤ 1 + C * a / (θ - a) := by
  have hθa : 0 < θ - a := sub_pos.mpr haθ
  have hf_nn : 0 ≤ᵐ[μ] (fun ω => |X ω|) :=
    ae_of_all _ (fun ω => abs_nonneg (X ω))
  have hg_int : ∀ s : ℝ, 0 < s →
      IntervalIntegrable (fun u : ℝ => a * Real.exp (a * u)) volume 0 s := by
    intro s hs
    exact (by fun_prop : Continuous (fun u : ℝ => a * Real.exp (a * u))).intervalIntegrable 0 s
  have hg_nn : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ a * Real.exp (a * u) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact mul_nonneg ha₀ (Real.exp_pos _).le
  have hprim (x : ℝ) :
      (∫ u in (0 : ℝ)..x, a * Real.exp (a * u)) = Real.exp (a * x) - 1 := by
    have hderiv : deriv (fun u : ℝ => Real.exp (a * u)) =
        (fun u : ℝ => a * Real.exp (a * u)) := by
      funext u
      have hd : HasDerivAt (fun v : ℝ => Real.exp (a * v))
          (a * Real.exp (a * u)) u := by
        simpa only [id_eq, mul_one, mul_comm] using
          ((hasDerivAt_id u).const_mul a).exp
      exact hd.deriv
    calc
      (∫ u in (0 : ℝ)..x, a * Real.exp (a * u)) =
          ∫ u in (0 : ℝ)..x, deriv (fun v : ℝ => Real.exp (a * v)) u := by
            rw [hderiv]
      _ = Real.exp (a * x) - Real.exp (a * (0 : ℝ)) := by
            apply intervalIntegral.integral_deriv_eq_sub
            · intro u hu
              fun_prop
            · rw [hderiv]
              exact (by fun_prop : Continuous (fun u : ℝ => a * Real.exp (a * u))).intervalIntegrable 0 x
      _ = Real.exp (a * x) - 1 := by simp
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul
    (μ := μ) (f := fun ω => |X ω|) (g := fun u : ℝ => a * Real.exp (a * u))
    hf_nn hX.abs.aemeasurable hg_int hg_nn
  simp_rw [hprim] at hlayer
  have hexp_int : IntegrableOn (fun u : ℝ => C * a * Real.exp (-(θ - a) * u))
      (Ioi (0 : ℝ)) := by
    exact (integrableOn_exp_mul_Ioi (a := -(θ - a)) (by linarith) 0).const_mul (C * a)
  have hright :
      (∫⁻ u in Ioi (0 : ℝ),
        μ {ω | u < |X ω|} * ENNReal.ofReal (a * Real.exp (a * u))) ≤
        ENNReal.ofReal (C * a / (θ - a)) := by
    calc
      (∫⁻ u in Ioi (0 : ℝ),
          μ {ω | u < |X ω|} * ENNReal.ofReal (a * Real.exp (a * u))) ≤
          ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (C * a * Real.exp (-(θ - a) * u)) := by
        apply lintegral_mono_ae
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
        have hu₀ : 0 ≤ u := hu.le
        calc
          μ {ω | u < |X ω|} * ENNReal.ofReal (a * Real.exp (a * u)) ≤
              ENNReal.ofReal (C * Real.exp (-θ * u)) *
                ENNReal.ofReal (a * Real.exp (a * u)) := by
            exact mul_le_mul_of_nonneg_right (htail u hu₀)
              (by positivity)
          _ = ENNReal.ofReal ((C * Real.exp (-θ * u)) *
                (a * Real.exp (a * u))) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le)]
          _ = ENNReal.ofReal (C * a * Real.exp (-(θ - a) * u)) := by
            congr 1
            rw [show -(θ - a) * u = -θ * u + a * u by ring, Real.exp_add]
            ring
      _ = ENNReal.ofReal (∫ u in Ioi (0 : ℝ),
            C * a * Real.exp (-(θ - a) * u)) := by
        symm
        apply ofReal_integral_eq_lintegral_ofReal hexp_int
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
        positivity
      _ = ENNReal.ofReal (C * a / (θ - a)) := by
        congr 1
        rw [MeasureTheory.integral_const_mul,
          integral_exp_mul_Ioi (a := -(θ - a)) (by linarith) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp [ne_of_gt hθa]
  have hsub_lintegral :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (a * |X ω|) - 1) ∂μ) ≤
        ENNReal.ofReal (C * a / (θ - a)) := by
    rw [hlayer]
    exact hright
  have hsub_nn : 0 ≤ᵐ[μ] (fun ω => Real.exp (a * |X ω|) - 1) := by
    filter_upwards with ω
    have harg : 0 ≤ a * |X ω| := mul_nonneg ha₀ (abs_nonneg _)
    have := Real.exp_le_exp.mpr harg
    simp only [Real.exp_zero] at this
    exact sub_nonneg.mpr this
  have hsub_int : Integrable (fun ω => Real.exp (a * |X ω|) - 1) μ := by
    refine ⟨?_, (hasFiniteIntegral_iff_ofReal hsub_nn).2
      (lt_of_le_of_lt hsub_lintegral ENNReal.ofReal_lt_top)⟩
    exact hX.abs.const_mul a |>.exp |>.sub_const 1 |>.aestronglyMeasurable
  have hexp_int' : Integrable (fun ω => Real.exp (a * |X ω|)) μ := by
    have hadd := hsub_int.add (integrable_const (1 : ℝ))
    have heq : (fun ω => Real.exp (a * |X ω|)) =
        (fun ω => Real.exp (a * |X ω|) - 1) + fun _ => (1 : ℝ) := by
      funext ω
      simp only [Pi.add_apply, sub_add_cancel]
    rw [heq]
    exact hadd
  have hsub_integral : (∫ ω, (Real.exp (a * |X ω|) - 1) ∂μ) ≤
      C * a / (θ - a) := by
    have h := hsub_lintegral
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  refine ⟨hexp_int', ?_⟩
  calc
    (∫ ω, Real.exp (a * |X ω|) ∂μ) =
        ∫ ω, ((Real.exp (a * |X ω|) - 1) + 1) ∂μ := by
      congr 1 with ω
      ring
    _ = (∫ ω, (Real.exp (a * |X ω|) - 1) ∂μ) + ∫ _ω, (1 : ℝ) ∂μ := by
      rw [integral_add hsub_int (integrable_const 1)]
    _ = (∫ ω, (Real.exp (a * |X ω|) - 1) ∂μ) + 1 := by simp
    _ ≤ C * a / (θ - a) + 1 := by linarith
    _ = 1 + C * a / (θ - a) := by ring

/-- Uniform MGF bounds on any fixed side of the origin strictly inside the
exponential-tail rate. -/
lemma integrable_exp_mul_and_mgf_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {C θ t : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (ht : |t| < θ)
    (htail : ∀ x : ℝ, 0 ≤ x →
      μ {ω | x < |X ω|} ≤ ENNReal.ofReal (C * Real.exp (-θ * x))) :
    Integrable (fun ω => Real.exp (t * X ω)) μ ∧
      mgf X μ t ≤ 1 + C * |t| / (θ - |t|) := by
  obtain ⟨hexp_int, hexp_bound⟩ := integrable_and_integral_exp_abs_le_of_tail
    hX hC hθ (abs_nonneg t) ht htail
  have hpoint (ω : Ω) : Real.exp (t * X ω) ≤ Real.exp (|t| * |X ω|) := by
    apply Real.exp_le_exp.mpr
    calc
      t * X ω ≤ |t * X ω| := le_abs_self _
      _ = |t| * |X ω| := abs_mul _ _
  have hint : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    apply hexp_int.mono' (hX.const_mul t).exp.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact hpoint ω
  refine ⟨hint, ?_⟩
  rw [mgf]
  exact (integral_mono hint hexp_int hpoint).trans hexp_bound

/-- A fixed family with a common exponential tail bound has a common MGF
bound.  The bound depends only on `C`, `θ`, and `t`, not on the family member. -/
lemma uniform_mgf_le_of_tail
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ι → Ω → ℝ} (hL : ∀ i, Measurable (L i)) {C θ t : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (ht : |t| < θ)
    (htail : ∀ i (x : ℝ), 0 ≤ x →
      μ {ω | x < |L i ω|} ≤ ENNReal.ofReal (C * Real.exp (-θ * x))) :
    (∀ i, Integrable (fun ω => Real.exp (t * L i ω)) μ) ∧
      (∀ i, mgf (L i) μ t ≤ 1 + C * |t| / (θ - |t|)) := by
  constructor
  · intro i
    exact (integrable_exp_mul_and_mgf_le_of_tail (hL i) hC hθ ht (htail i)).1
  · intro i
    exact (integrable_exp_mul_and_mgf_le_of_tail (hL i) hC hθ ht (htail i)).2

/-- Real polynomial moments are controlled by one absolute exponential
moment.  The exponent `q` is a real power, as in the statement that every
fixed power of `|L_m|` is uniformly integrable. -/
lemma integrable_rpow_abs_and_integral_le_of_exp_abs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {a B q : ℝ}
    (ha : 0 < a) (hq : 0 ≤ q)
    (hexp_int : Integrable (fun ω => Real.exp (a * |X ω|)) μ)
    (hexp_bound : (∫ ω, Real.exp (a * |X ω|) ∂μ) ≤ B) :
    Integrable (fun ω => |X ω| ^ q) μ ∧
      (∫ ω, |X ω| ^ q ∂μ) ≤ (q / a) ^ q * B := by
  have hpoint (ω : Ω) : |X ω| ^ q ≤ (q / a) ^ q * Real.exp (a * |X ω|) := by
    simpa only [abs_of_pos ha] using
      rpow_abs_le_mul_exp_abs (X ω) hq (t := a) ha.ne'
  have hdom : Integrable (fun ω => (q / a) ^ q * Real.exp (a * |X ω|)) μ :=
    hexp_int.const_mul ((q / a) ^ q)
  have hmeas : AEStronglyMeasurable (fun ω => |X ω| ^ q) μ := by
    fun_prop
  have hint : Integrable (fun ω => |X ω| ^ q) μ := by
    apply hdom.mono' hmeas
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact hpoint ω
  refine ⟨hint, ?_⟩
  calc
    (∫ ω, |X ω| ^ q ∂μ) ≤
        ∫ ω, (q / a) ^ q * Real.exp (a * |X ω|) ∂μ :=
      integral_mono hint hdom hpoint
    _ = (q / a) ^ q * ∫ ω, Real.exp (a * |X ω|) ∂μ := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ (q / a) ^ q * B :=
      mul_le_mul_of_nonneg_left hexp_bound
        (Real.rpow_nonneg (div_nonneg hq ha.le) q)

/-- The common tail estimate gives a common bound on every fixed real moment,
including its integrability, for the whole family. -/
lemma uniform_rpow_abs_moment_of_tail
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ι → Ω → ℝ} (hL : ∀ i, Measurable (L i)) {C θ a q : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (ha₀ : 0 < a) (haθ : a < θ) (hq : 0 ≤ q)
    (htail : ∀ i (x : ℝ), 0 ≤ x →
      μ {ω | x < |L i ω|} ≤ ENNReal.ofReal (C * Real.exp (-θ * x))) :
    ∀ i, Integrable (fun ω => |L i ω| ^ q) μ ∧
      (∫ ω, |L i ω| ^ q ∂μ) ≤ (q / a) ^ q * (1 + C * a / (θ - a)) := by
  intro i
  obtain ⟨hexp_int, hexp_bound⟩ := integrable_and_integral_exp_abs_le_of_tail
    (hL i) hC hθ ha₀.le haθ (htail i)
  exact integrable_rpow_abs_and_integral_le_of_exp_abs
    (hL i) ha₀ hq hexp_int hexp_bound

/-- Every fixed nonnegative real power is uniformly integrable under the
common exponential-tail estimate.  The proof uses the doubling trick
`y ≤ y²/K` on `K ≤ y`, so no truncation or moment bound is assumed. -/
lemma uniformIntegrable_rpow_abs_of_tail
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ι → Ω → ℝ} (hL : ∀ i, Measurable (L i)) {C θ a q : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (ha : 0 < a) (haθ : a < θ) (hq : 0 ≤ q)
    (htail : ∀ i (x : ℝ), 0 ≤ x →
      μ {ω | x < |L i ω|} ≤ ENNReal.ofReal (C * Real.exp (-θ * x))) :
    UniformIntegrable (fun i ω => |L i ω| ^ q) 1 μ := by
  by_cases hq_zero : q = 0
  · subst q
    have hconst : UniformIntegrable (fun _ : ι => fun _ : Ω => (1 : ℝ)) 1 μ :=
      uniformIntegrable_const le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.mpr (integrable_const (1 : ℝ)))
    simpa using hconst
  have hθa : 0 < θ - a := sub_pos.mpr haθ
  let B : ℝ := (2 * q / a) ^ (2 * q) * (1 + C * a / (θ - a))
  have hB : 0 ≤ B := by
    apply mul_nonneg
    · exact Real.rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) hq) ha.le) _
    · positivity
  have hmoment (i : ι) : Integrable (fun ω => |L i ω| ^ (2 * q)) μ ∧
      (∫ ω, |L i ω| ^ (2 * q) ∂μ) ≤ B := by
    exact uniform_rpow_abs_moment_of_tail hL hC hθ ha haθ
      (mul_nonneg (by norm_num) hq) htail i
  have hf_meas (i : ι) : Measurable (fun ω => |L i ω| ^ q) :=
    (Real.continuous_rpow_const hq).measurable.comp (hL i).abs
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun i => (hf_meas i).aestronglyMeasurable)
  intro ε hε
  let K : ℝ := (B + 1) / ε
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hBK : B / K ≤ ε := by
    apply (div_le_iff₀ hK).2
    have heq : ε * K = B + 1 := by
      dsimp [K]
      field_simp
    rw [heq]
    linarith
  refine ⟨K.toNNReal, fun i => ?_⟩
  let F : Ω → ℝ := {x | K.toNNReal ≤ ‖|L i x| ^ q‖₊}.indicator
    (fun x => |L i x| ^ q)
  have hset : MeasurableSet {x | K.toNNReal ≤ ‖|L i x| ^ q‖₊} :=
    measurableSet_le measurable_const (hf_meas i).nnnorm
  have hF_bound (x : Ω) : ‖F x‖ ≤ |L i x| ^ (2 * q) / K := by
    dsimp only [F]
    by_cases hx : x ∈ {x | K.toNNReal ≤ ‖|L i x| ^ q‖₊}
    · have hx' : K.toNNReal ≤ ‖|L i x| ^ q‖₊ := hx
      have hxK : K ≤ |L i x| ^ q := by
        have hcast : (K.toNNReal : ℝ) ≤ (‖|L i x| ^ q‖₊ : ℝ) := by
          exact_mod_cast hx'
        rw [Real.coe_toNNReal K hK.le, coe_nnnorm,
          Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)] at hcast
        exact hcast
      rw [Set.indicator_of_mem hx,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
      apply (le_div_iff₀ hK).2
      calc
        |L i x| ^ q * K ≤ |L i x| ^ q * |L i x| ^ q :=
          mul_le_mul_of_nonneg_left hxK (Real.rpow_nonneg (abs_nonneg _) q)
        _ = (|L i x| ^ q) ^ 2 := by ring
        _ = (|L i x| ^ q) ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = |L i x| ^ (q * 2) := (Real.rpow_mul (abs_nonneg _) q 2).symm
        _ = |L i x| ^ (2 * q) := by congr 1; ring
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
  have hF_int : Integrable F μ := by
    apply ((hmoment i).1.div_const K).mono'
      ((hf_meas i).indicator hset).aestronglyMeasurable
    exact ae_of_all _ hF_bound
  have hreal : (∫ x, ‖F x‖ ∂μ) ≤ ε := by
    calc
      (∫ x, ‖F x‖ ∂μ) ≤ ∫ x, |L i x| ^ (2 * q) / K ∂μ :=
        integral_mono hF_int.norm ((hmoment i).1.div_const K) hF_bound
      _ = (∫ x, |L i x| ^ (2 * q) ∂μ) / K := by
        rw [MeasureTheory.integral_div]
      _ ≤ B / K := div_le_div_of_nonneg_right (hmoment i).2 hK.le
      _ ≤ ε := hBK
  have hmem : MemLp F 1 μ := memLp_one_iff_integrable.mpr hF_int
  change eLpNorm F 1 μ ≤ ENNReal.ofReal ε
  rw [hmem.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Clamp to `[-K,K]`. -/
noncomputable def clampLevel (K x : ℝ) : ℝ := max (-K) (min x K)

lemma abs_clampLevel_le {K x : ℝ} (hK : 0 ≤ K) :
    |clampLevel K x| ≤ K := by
  rw [clampLevel, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- A bounded continuous truncation of `x ↦ exp (t*x)`. -/
noncomputable def expClamp (t K x : ℝ) : ℝ := Real.exp (t * clampLevel K x)

lemma continuous_expClamp (t K : ℝ) : Continuous (expClamp t K) := by
  unfold expClamp clampLevel
  fun_prop

lemma expClamp_le_exp_abs_level {t K x : ℝ} (hK : 0 ≤ K) :
    expClamp t K x ≤ Real.exp (|t| * K) := by
  apply Real.exp_le_exp.mpr
  calc
    t * clampLevel K x ≤ |t * clampLevel K x| := le_abs_self _
    _ = |t| * |clampLevel K x| := abs_mul _ _
    _ ≤ |t| * K :=
      mul_le_mul_of_nonneg_left (abs_clampLevel_le hK) (abs_nonneg t)

/-- The same truncated exponential as a bounded continuous map. -/
noncomputable def expClampBCF (t K : ℝ) (hK : 0 ≤ K) : ℝ →ᵇ ℝ := by
  apply BoundedContinuousFunction.mkOfBound ⟨expClamp t K, continuous_expClamp t K⟩
    (2 * Real.exp (|t| * K))
  intro x y
  rw [Real.dist_eq]
  calc
    |expClamp t K x - expClamp t K y| ≤ |expClamp t K x| + |expClamp t K y| := abs_sub _ _
    _ = expClamp t K x + expClamp t K y := by
      simp only [expClamp, abs_of_nonneg (Real.exp_pos _).le]
    _ ≤ Real.exp (|t| * K) + Real.exp (|t| * K) :=
      add_le_add (expClamp_le_exp_abs_level hK) (expClamp_le_exp_abs_level hK)
    _ = 2 * Real.exp (|t| * K) := by ring

@[simp] lemma expClampBCF_apply (t K x : ℝ) (hK : 0 ≤ K) :
    expClampBCF t K hK x = expClamp t K x := rfl

/-- Bounded-continuous expectations for convergence in distribution, on the
original probability spaces rather than on the image laws. -/
lemma tendsto_integral_BCF_of_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {L : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution L atTop Z (fun _ => μ) ν)
    (F : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (L n ω) ∂μ) atTop
      (𝓝 (∫ ω, F (Z ω) ∂ν)) := by
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto) F
  simp only [ProbabilityMeasure.coe_mk] at ht
  have heq : (fun n => ∫ r, F r ∂(μ.map (L n))) =
      (fun n => ∫ ω, F (L n ω) ∂μ) := by
    funext n
    exact integral_map (h.forall_aemeasurable n) F.continuous.aestronglyMeasurable
  rw [heq, integral_map h.aemeasurable_limit F.continuous.aestronglyMeasurable] at ht
  exact ht

/-- The limiting law inherits the same open exponential tail bound by the
Portmanteau lower bound for open sets.  No tail hypothesis on the limiting
random variable is needed. -/
lemma exp_tail_limit_of_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {L : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution L atTop Z (fun _ => μ) ν)
    {C θ : ℝ}
    (htail : ∀ᶠ n in atTop, ∀ (x : ℝ), 0 ≤ x →
      μ {ω | x < |L n ω|} ≤ ENNReal.ofReal (C * Real.exp (-θ * x)))
    (x : ℝ) (hx : 0 ≤ x) :
    ν {ω | x < |Z ω|} ≤ ENNReal.ofReal (C * Real.exp (-θ * x)) := by
  let P : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨μ.map (L n), Measure.isProbabilityMeasure_map (h.forall_aemeasurable n)⟩
  let P0 : ProbabilityMeasure ℝ :=
    ⟨ν.map Z, Measure.isProbabilityMeasure_map h.aemeasurable_limit⟩
  have hP : Tendsto P atTop (𝓝 P0) := h.tendsto
  have hopen : IsOpen {y : ℝ | x < |y|} :=
    isOpen_lt continuous_const continuous_abs
  have hmeas : MeasurableSet {y : ℝ | x < |y|} := hopen.measurableSet
  have htailLaw : ∀ᶠ n in atTop,
      (μ.map (L n)) {y : ℝ | x < |y|} ≤
        ENNReal.ofReal (C * Real.exp (-θ * x)) := by
    filter_upwards [htail] with n hn
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hmeas]
    exact hn x hx
  have hinf : atTop.liminf (fun n => (P n : Measure ℝ) {y : ℝ | x < |y|}) ≤
      ENNReal.ofReal (C * Real.exp (-θ * x)) := by
    apply liminf_le_of_frequently_le'
    exact htailLaw.frequently
  have hlimit := (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP hopen).trans hinf
  change (ν.map Z) {y : ℝ | x < |y|} ≤ _ at hlimit
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hmeas] at hlimit
  exact hlimit

lemma expClamp_eq_self_of_abs_le {t K x : ℝ} (_hK : 0 ≤ K) (hx : |x| ≤ K) :
    expClamp t K x = Real.exp (t * x) := by
  have hxlow : -K ≤ x := neg_le_of_abs_le hx
  have hxupp : x ≤ K := le_of_abs_le hx
  simp [expClamp, clampLevel, min_eq_left hxupp, max_eq_right hxlow]

/-- Quantitative truncation of an MGF using an exponential moment at a
strictly larger rate. -/
lemma mgf_sub_integral_expClamp_le_of_exp_abs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {t b M K : ℝ}
    (hbt : |t| < b) (_hM : 0 ≤ M) (hK : 0 ≤ K)
    (hexp_int : Integrable (fun ω => Real.exp (b * |X ω|)) μ)
    (hexp_bound : (∫ ω, Real.exp (b * |X ω|) ∂μ) ≤ M) :
    |mgf X μ t - ∫ ω, expClamp t K (X ω) ∂μ| ≤
      2 * Real.exp (-(b - |t|) * K) * M := by
  have hb : 0 < b := (abs_nonneg t).trans_lt hbt
  have hint : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    apply hexp_int.mono' (hX.const_mul t).exp.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, Real.abs_exp]
    apply Real.exp_le_exp.mpr
    calc
      t * X ω ≤ |t * X ω| := le_abs_self _
      _ = |t| * |X ω| := abs_mul _ _
      _ ≤ b * |X ω| :=
        mul_le_mul_of_nonneg_right hbt.le (abs_nonneg _)
  have hF_int : Integrable (fun ω => expClamp t K (X ω)) μ := by
    apply Integrable.of_bound ((continuous_expClamp t K).measurable.comp hX).aestronglyMeasurable
      (Real.exp (|t| * K))
    filter_upwards with ω
    change ‖expClamp t K (X ω)‖ ≤ Real.exp (|t| * K)
    rw [show ‖expClamp t K (X ω)‖ = expClamp t K (X ω) from
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact expClamp_le_exp_abs_level hK
  have herr (x : ℝ) : |Real.exp (t * x) - expClamp t K x| ≤
      2 * Real.exp (-(b - |t|) * K) * Real.exp (b * |x|) := by
    by_cases hx : K < |x|
    · have hfirst : Real.exp (t * x) ≤ Real.exp (|t| * |x|) := by
        apply Real.exp_le_exp.mpr
        calc
          t * x ≤ |t * x| := le_abs_self _
          _ = |t| * |x| := abs_mul _ _
      have hsecond : Real.exp (|t| * K) ≤ Real.exp (|t| * |x|) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg t)
      have hdec : -(b - |t|) * |x| ≤ -(b - |t|) * K := by
        have hmul := mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr hbt.le)
        nlinarith
      have hstep : Real.exp (|t| * |x|) ≤
          Real.exp (b * |x|) * Real.exp (-(b - |t|) * K) := by
        calc
          Real.exp (|t| * |x|) =
              Real.exp (b * |x|) * Real.exp (-(b - |t|) * |x|) := by
            rw [← Real.exp_add]
            congr 1
            ring
          _ ≤ Real.exp (b * |x|) * Real.exp (-(b - |t|) * K) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdec) (Real.exp_pos _).le
      calc
        |Real.exp (t * x) - expClamp t K x| ≤
            |Real.exp (t * x)| + |expClamp t K x| := abs_sub _ _
        _ = Real.exp (t * x) + expClamp t K x := by
          rw [abs_of_nonneg (Real.exp_pos _).le]
          simp only [expClamp, abs_of_nonneg (Real.exp_pos _).le]
        _ ≤ Real.exp (|t| * |x|) + Real.exp (|t| * K) :=
          add_le_add hfirst (expClamp_le_exp_abs_level hK)
        _ ≤ 2 * Real.exp (|t| * |x|) := by linarith
        _ ≤ 2 * (Real.exp (b * |x|) * Real.exp (-(b - |t|) * K)) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = 2 * Real.exp (-(b - |t|) * K) * Real.exp (b * |x|) := by ring
    · have hxle : |x| ≤ K := le_of_not_gt hx
      rw [expClamp_eq_self_of_abs_le hK hxle, sub_self, abs_zero]
      positivity
  have hdom : Integrable (fun ω =>
      2 * Real.exp (-(b - |t|) * K) * Real.exp (b * |X ω|)) μ :=
    hexp_int.const_mul (2 * Real.exp (-(b - |t|) * K))
  calc
    |mgf X μ t - ∫ ω, expClamp t K (X ω) ∂μ| =
        ‖∫ ω, (Real.exp (t * X ω) - expClamp t K (X ω)) ∂μ‖ := by
      rw [mgf, integral_sub hint hF_int]
      rfl
    _ ≤ ∫ ω, ‖Real.exp (t * X ω) - expClamp t K (X ω)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω, 2 * Real.exp (-(b - |t|) * K) * Real.exp (b * |X ω|) ∂μ := by
      apply integral_mono (hint.sub hF_int).norm hdom
      intro ω
      exact herr (X ω)
    _ = 2 * Real.exp (-(b - |t|) * K) * ∫ ω, Real.exp (b * |X ω|) ∂μ := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ 2 * Real.exp (-(b - |t|) * K) * M :=
      mul_le_mul_of_nonneg_left hexp_bound (by positivity)

/-- Convert the manuscript's real-valued probability tail inequality to the
ENNReal form used by layer cake. -/
lemma ennreal_abs_tail_le_of_real_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {C θ x : ℝ}
    (h : μ.real {ω | x < |X ω|} ≤ C * Real.exp (-θ * x)) :
    μ {ω | x < |X ω|} ≤ ENNReal.ofReal (C * Real.exp (-θ * x)) := by
  have hfin : μ {ω | x < |X ω|} ≠ ∞ := measure_ne_top _ _
  have hof := ENNReal.ofReal_le_ofReal h
  rw [Measure.real, ENNReal.ofReal_toReal hfin] at hof
  exact hof

/-- **R19 MGF convergence from Lemma 5.3.**  If `L n ⇒ Z` and the sequence
has the manuscript's uniform exponential tail, then `mgf (L n) t → mgf Z t`
at every fixed `|t| < θ`.  The proof also derives the necessary tail and
exponential-moment bounds for `Z`; it does not assume them separately. -/
lemma tendsto_mgf_of_tendstoInDistribution_of_tail
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {L : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution L atTop Z (fun _ => μ) ν)
    (hL : ∀ n, Measurable (L n)) (hZ : Measurable Z) {C θ t : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (ht : |t| < θ)
    (htail : ∀ᶠ n in atTop, ∀ (x : ℝ), 0 ≤ x →
      μ {ω | x < |L n ω|} ≤ ENNReal.ofReal (C * Real.exp (-θ * x))) :
    Tendsto (fun n => mgf (L n) μ t) atTop (𝓝 (mgf Z ν t)) := by
  let b : ℝ := (|t| + θ) / 2
  let M : ℝ := 1 + C * b / (θ - b)
  have hbt : |t| < b := by
    dsimp [b]
    linarith
  have hbθ : b < θ := by
    dsimp [b]
    linarith
  have hb : 0 ≤ b := (abs_nonneg t).trans hbt.le
  have hM : 0 ≤ M := by
    dsimp [M]
    have : 0 < θ - b := sub_pos.mpr hbθ
    positivity
  have hexpZ : Integrable (fun ω => Real.exp (b * |Z ω|)) ν ∧
      (∫ ω, Real.exp (b * |Z ω|) ∂ν) ≤ M := by
    apply integrable_and_integral_exp_abs_le_of_tail hZ hC hθ hb hbθ
    exact exp_tail_limit_of_tendstoInDistribution μ ν h htail
  have hdecay : Tendsto (fun K : ℝ =>
      2 * Real.exp (-(b - |t|) * K) * M) atTop (𝓝 0) := by
    have hδ : 0 < b - |t| := sub_pos.mpr hbt
    have harg : Tendsto (fun K : ℝ => -(b - |t|) * K) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hδ)
    have he : Tendsto (fun K : ℝ => Real.exp (-(b - |t|) * K)) atTop (𝓝 0) := by
      change Tendsto (Real.exp ∘ (fun K : ℝ => -(b - |t|) * K)) atTop (𝓝 0)
      exact Real.tendsto_exp_atBot.comp harg
    have hm := (he.const_mul 2).mul_const M
    simpa using hm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hevent : ∀ᶠ K : ℝ in atTop,
      0 < K ∧ 2 * Real.exp (-(b - |t|) * K) * M < ε / 3 :=
    (eventually_gt_atTop 0).and (hdecay.eventually_lt_const hε3)
  obtain ⟨K, hK, hεK⟩ := hevent.exists
  have hF := tendsto_integral_BCF_of_tendstoInDistribution μ ν h
    (expClampBCF t K hK.le)
  have hzero : Tendsto (fun n =>
      (∫ ω, expClamp t K (L n ω) ∂μ) - ∫ ω, expClamp t K (Z ω) ∂ν)
      atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => ∫ ω, expClampBCF t K hK.le (Z ω) ∂ν)
        atTop (𝓝 (∫ ω, expClampBCF t K hK.le (Z ω) ∂ν)) := tendsto_const_nhds
    have hsub := hF.sub hconst
    simpa only [sub_self, expClampBCF_apply] using hsub
  have habszero : Tendsto (fun n =>
      |(∫ ω, expClamp t K (L n ω) ∂μ) - ∫ ω, expClamp t K (Z ω) ∂ν|)
      atTop (𝓝 0) := by
    simpa using hzero.abs
  filter_upwards [htail, habszero.eventually_lt_const hε3] with n htailn hn
  rw [Real.dist_eq]
  have hexpLn : Integrable (fun ω => Real.exp (b * |L n ω|)) μ ∧
      (∫ ω, Real.exp (b * |L n ω|) ∂μ) ≤ M := by
    exact integrable_and_integral_exp_abs_le_of_tail
      (hL n) hC hθ hb hbθ (htailn)
  have herrL : |mgf (L n) μ t - ∫ ω, expClamp t K (L n ω) ∂μ| ≤
      2 * Real.exp (-(b - |t|) * K) * M :=
    mgf_sub_integral_expClamp_le_of_exp_abs (hL n) hbt hM hK.le
      hexpLn.1 hexpLn.2
  have herrZ : |(∫ ω, expClamp t K (Z ω) ∂ν) - mgf Z ν t| ≤
      2 * Real.exp (-(b - |t|) * K) * M := by
    rw [abs_sub_comm]
    exact mgf_sub_integral_expClamp_le_of_exp_abs hZ hbt hM hK.le
      hexpZ.1 hexpZ.2
  calc
    |mgf (L n) μ t - mgf Z ν t| ≤
        |mgf (L n) μ t - ∫ ω, expClamp t K (L n ω) ∂μ| +
          |(∫ ω, expClamp t K (L n ω) ∂μ) - ∫ ω, expClamp t K (Z ω) ∂ν| +
          |(∫ ω, expClamp t K (Z ω) ∂ν) - mgf Z ν t| := by
      calc
        |mgf (L n) μ t - mgf Z ν t| ≤
            |mgf (L n) μ t - ∫ ω, expClamp t K (L n ω) ∂μ| +
              |(∫ ω, expClamp t K (L n ω) ∂μ) - mgf Z ν t| :=
          abs_sub_le _ _ _
        _ ≤ |mgf (L n) μ t - ∫ ω, expClamp t K (L n ω) ∂μ| +
              (|(∫ ω, expClamp t K (L n ω) ∂μ) - ∫ ω, expClamp t K (Z ω) ∂ν| +
                |(∫ ω, expClamp t K (Z ω) ∂ν) - mgf Z ν t|) :=
          add_le_add (le_refl _) (abs_sub_le _ _ _)
        _ = _ := by ring
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- The same R19 convergence theorem with the source's ordinary real-valued
probabilities.  The tail is required only eventually in `m`, as in Lemma 5.3. -/
lemma tendsto_mgf_of_tendstoInDistribution_of_real_tail
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {L : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution L atTop Z (fun _ => μ) ν)
    (hL : ∀ n, Measurable (L n)) (hZ : Measurable Z) {C θ t : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (ht : |t| < θ)
    (htail : ∀ᶠ n in atTop, ∀ (x : ℝ), 0 ≤ x →
      μ.real {ω | x < |L n ω|} ≤ C * Real.exp (-θ * x)) :
    Tendsto (fun n => mgf (L n) μ t) atTop (𝓝 (mgf Z ν t)) := by
  apply tendsto_mgf_of_tendstoInDistribution_of_tail μ ν h hL hZ hC hθ ht
  filter_upwards [htail] with n hn x hx
  exact ennreal_abs_tail_le_of_real_tail_le (hn x hx)

end Berw
