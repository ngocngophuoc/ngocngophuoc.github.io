import Berw.FullProfile
import Mathlib.MeasureTheory.Measure.Portmanteau

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Set
open Classical

namespace Berw

/-- The common atom weight `1 / m^p`, as a nonnegative real.  The value at
`m = 0` is irrelevant to the limit but makes the definition total. -/
noncomputable def empiricalWeight (p : I) (m : ℕ) : ℝ≥0 :=
  ⟨((m : ℝ) ^ (p : ℝ))⁻¹, inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩

/-- The manuscript's position `j / m`, with zero-based `j : Fin m`
representing manuscript index `j.1 + 1`. -/
noncomputable def empiricalPoint {m : ℕ} (j : Fin m) : I :=
  ⟨(j.1 + 1 : ℝ) / m, by
    have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
    constructor
    · positivity
    · apply (div_le_one₀ (by exact_mod_cast hm)).2
      exact_mod_cast (Nat.succ_le_of_lt j.isLt)⟩

/-- The actual weighted empirical finite measure in R23:
`(1 / m^p) * ∑ j : Fin m, Y_{j+1} δ_{(j+1)/m}`. -/
noncomputable def empiricalMeasure (p : I) (m : ℕ) (ω : FullPath) : FiniteMeasure I :=
  ⟨∑ j : Fin m, (((stepBit (ω j) : ℕ) : ℝ≥0) * empiricalWeight p m) •
      Measure.dirac (empiricalPoint j), inferInstance⟩

lemma empiricalMeasure_real_apply (p : I) (m : ℕ) (ω : FullPath)
    {s : Set I} (hs : MeasurableSet s) :
    (empiricalMeasure p m ω : Measure I).real s =
      ∑ j : Fin m, if empiricalPoint j ∈ s then
        (stepBit (ω j) : ℝ) * ((m : ℝ) ^ (p : ℝ))⁻¹ else 0 := by
  classical
  rw [show (empiricalMeasure p m ω : Measure I) =
    ∑ j : Fin m, (((stepBit (ω j) : ℕ) : ℝ≥0) * empiricalWeight p m) •
      Measure.dirac (empiricalPoint j) from rfl]
  simp only [Measure.real, Measure.coe_finsetSum, Finset.sum_apply]
  rw [ENNReal.toReal_sum (fun j _hj => measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : empiricalPoint j ∈ s <;>
    simp [Measure.real, Measure.dirac_apply, h, empiricalWeight, NNReal.coe_mul] <;> norm_cast

/-- `fullCountAt N` is the sum over the first `N` zero-based path bits,
including `N = 0`. -/
lemma fullCountAt_eq_sum_range (N : ℕ) (ω : FullPath) :
    fullCountAt N ω = ∑ j ∈ Finset.range N, stepBit (ω j) := by
  by_cases hN : N = 0
  · simp [fullCountAt, hN]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    simp [fullCountAt, prefixCount]

/-- Exact cumulative mass of the actual empirical measure.  This is the
measure-theoretic form of the manuscript's `S_floor(ms) / m^p` identity. -/
lemma empiricalMeasure_real_Iic (p : I) (m : ℕ) (s : I) (ω : FullPath) :
    (empiricalMeasure p m ω : Measure I).real (Iic s) = profileMass p s m ω := by
  classical
  rw [empiricalMeasure_real_apply p m ω measurableSet_Iic]
  by_cases hm : m = 0
  · subst m
    simp [profileMass, fullCountAt]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_ne_zero hm
  have hpoint (j : Fin m) : empiricalPoint j ∈ Iic s ↔
      j.1 + 1 ≤ Nat.floor ((s : ℝ) * (m : ℝ)) := by
    change ((j.1 + 1 : ℝ) / (m : ℝ) ≤ (s : ℝ)) ↔ _
    rw [div_le_iff₀ hmpos]
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Nat.le_floor_iff (α := ℝ) (n := j.1 + 1)
        (a := (s : ℝ) * (m : ℝ)) (mul_nonneg s.2.1 (Nat.cast_nonneg m))).symm
  simp_rw [hpoint]
  let f : ℕ → ℝ := fun j => if j + 1 ≤ Nat.floor ((s : ℝ) * (m : ℝ)) then
    (stepBit (ω j) : ℝ) * ((m : ℝ) ^ (p : ℝ))⁻¹ else 0
  change (∑ j : Fin m, f j.1) = profileMass p s m ω
  rw [Fin.sum_univ_eq_sum_range f m]
  dsimp only [f]
  rw [profileMass, div_eq_mul_inv, fullCountAt_eq_sum_range, Nat.cast_sum, Finset.sum_mul]
  have hNfloor : Nat.floor ((s : ℝ) * (m : ℝ)) ≤ m := by
    have hsmul : (s : ℝ) * (m : ℝ) ≤ m := by
      nlinarith [s.2.1, s.2.2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hfloor := Nat.floor_le (mul_nonneg s.2.1 (Nat.cast_nonneg m))
    exact_mod_cast hfloor.trans hsmul
  let N := Nat.floor ((s : ℝ) * (m : ℝ))
  change (∑ j ∈ Finset.range m, if j + 1 ≤ N then
      (stepBit (ω j) : ℝ) * ((m : ℝ) ^ (p : ℝ))⁻¹ else 0) = _
  calc
    (∑ j ∈ Finset.range m, if j + 1 ≤ N then
        (stepBit (ω j) : ℝ) * ((m : ℝ) ^ (p : ℝ))⁻¹ else 0) =
        ∑ j ∈ Finset.range N, if j + 1 ≤ N then
          (stepBit (ω j) : ℝ) * ((m : ℝ) ^ (p : ℝ))⁻¹ else 0 := by
      symm
      apply Finset.sum_subset (by
        intro j hj
        simp only [Finset.mem_range] at hj ⊢
        omega)
      intro j hj hjs
      have hnot : ¬j + 1 ≤ N := by
        simp only [Finset.mem_range] at hjs
        omega
      simp [hnot]
    _ = ∑ j ∈ Finset.range N,
        (stepBit (ω j) : ℝ) * ((m : ℝ) ^ (p : ℝ))⁻¹ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hlt : j < N := Finset.mem_range.1 hj
      simp [show j + 1 ≤ N by omega]

lemma empiricalMeasure_mass (p : I) (m : ℕ) (ω : FullPath) :
    ((empiricalMeasure p m ω).mass : ℝ) = profileMass p 1 m ω := by
  change (empiricalMeasure p m ω : Measure I).real Set.univ = profileMass p 1 m ω
  rw [show (Set.univ : Set I) = Iic 1 by
    ext x
    simp only [Set.mem_univ, Set.mem_Iic, true_iff]
    exact x.2.2]
  exact empiricalMeasure_real_Iic p m 1 ω

/-- The limiting density `p s^(p-1)` on the unit interval.  Its value at
zero is immaterial; the finite-measure proof uses integrability on `(0,1]`. -/
noncomputable def profileDensity (p : I) (s : I) : ℝ :=
  (p : ℝ) * (s : ℝ) ^ ((p : ℝ) - 1)

lemma integrable_profileDensity {p : I} (hp : 0 < (p : ℝ)) :
    Integrable (profileDensity p) := by
  have h : IntervalIntegrable (fun x : ℝ => (p : ℝ) * x ^ ((p : ℝ) - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).const_mul _
  rw [intervalIntegrable_iff] at h
  have h' : IntegrableOn (fun x : ℝ => (p : ℝ) * x ^ ((p : ℝ) - 1)) I volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    simpa [uIoc_of_le zero_le_one] using h
  exact (integrableOn_iff_comap_subtypeVal measurableSet_Icc).1 h'

/-- The probability measure on `[0,1]` with density `p s^(p-1)`. -/
noncomputable def profileBaseMeasure {p : I} (hp : 0 < (p : ℝ)) : FiniteMeasure I :=
  ⟨volume.withDensity (fun s => ENNReal.ofReal (profileDensity p s)),
    isFiniteMeasure_withDensity_ofReal (integrable_profileDensity hp).2⟩

/-- The actual non-probability limit `Z * p s^(p-1) ds`. -/
noncomputable def profileLimitMeasure {p : I} (hp : 0 < (p : ℝ)) (Z : ℝ) : FiniteMeasure I :=
  Real.toNNReal Z • profileBaseMeasure hp

/-- Evaluation of the density measure on a measurable subset of the unit
interval, transported to an ordinary real integral. -/
lemma profileBaseMeasure_real_apply {p : I} (hp : 0 < (p : ℝ))
    {s : Set I} (hs : MeasurableSet s) :
    (profileBaseMeasure hp : Measure I).real s =
      ∫ x in Subtype.val '' s, (p : ℝ) * x ^ ((p : ℝ) - 1) := by
  have himg : MeasurableSet (Subtype.val '' s) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.2 hs
  have hglobal : IntegrableOn (fun x : ℝ => (p : ℝ) * x ^ ((p : ℝ) - 1)) I volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).2 (integrable_profileDensity hp)
  have hint : IntegrableOn (fun x : ℝ => (p : ℝ) * x ^ ((p : ℝ) - 1))
      (Subtype.val '' s) volume := hglobal.mono_set (Subtype.coe_image_subset I s)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Subtype.val '' s)]
      fun x : ℝ => (p : ℝ) * x ^ ((p : ℝ) - 1) := by
    filter_upwards [ae_restrict_mem himg] with x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact mul_nonneg hp.le (Real.rpow_nonneg y.2.1 _)
  rw [Measure.real]
  rw [show (profileBaseMeasure hp : Measure I) =
    volume.withDensity (fun s => ENNReal.ofReal (profileDensity p s)) from rfl]
  rw [withDensity_apply _ hs]
  change (∫⁻ x in s, ENNReal.ofReal ((p : ℝ) * (x : ℝ) ^ ((p : ℝ) - 1))
    ∂(Measure.comap Subtype.val volume)).toReal = _
  rw [setLIntegral_subtype (μ := volume) measurableSet_Icc s
    (fun x : ℝ => ENNReal.ofReal ((p : ℝ) * x ^ ((p : ℝ) - 1)))]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)

lemma image_unitInterval_Iic (s : I) :
    Subtype.val '' (Iic s) = Icc 0 (s : ℝ) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2.1, hy⟩
  · intro hx
    have hx1 : x ≤ 1 := hx.2.trans s.2.2
    exact ⟨⟨x, hx.1, hx1⟩, hx.2, rfl⟩

lemma profileBaseMeasure_real_Iic {p : I} (hp : 0 < (p : ℝ)) (s : I) :
    (profileBaseMeasure hp : Measure I).real (Iic s) = (s : ℝ) ^ (p : ℝ) := by
  rw [profileBaseMeasure_real_apply hp measurableSet_Iic, image_unitInterval_Iic,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le s.2.1,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (p : ℝ) - 1))]
  rw [show (p : ℝ) - 1 + 1 = p by ring]
  simp only [Real.one_rpow, Real.zero_rpow (ne_of_gt hp), sub_zero]
  field_simp

lemma profileBaseMeasure_real_singleton {p : I} (hp : 0 < (p : ℝ)) (a : I) :
    (profileBaseMeasure hp : Measure I).real {a} = 0 := by
  rw [profileBaseMeasure_real_apply hp (measurableSet_singleton a)]
  simp

lemma profileLimitMeasure_real_Iic {p : I} (hp : 0 < (p : ℝ)) {Z : ℝ}
    (hZ : 0 ≤ Z) (s : I) :
    (profileLimitMeasure hp Z : Measure I).real (Iic s) = Z * (s : ℝ) ^ (p : ℝ) := by
  rw [show (profileLimitMeasure hp Z : Measure I) =
    (Real.toNNReal Z : ℝ≥0) • (profileBaseMeasure hp : Measure I) from rfl]
  rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal Z hZ,
    profileBaseMeasure_real_Iic hp]

lemma profileLimitMeasure_real_singleton {p : I} (hp : 0 < (p : ℝ)) {Z : ℝ}
    (hZ : 0 ≤ Z) (a : I) :
    (profileLimitMeasure hp Z : Measure I).real {a} = 0 := by
  rw [show (profileLimitMeasure hp Z : Measure I) =
    (Real.toNNReal Z : ℝ≥0) • (profileBaseMeasure hp : Measure I) from rfl]
  rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal Z hZ,
    profileBaseMeasure_real_singleton hp, mul_zero]

lemma profileLimitMeasure_mass {p : I} (hp : 0 < (p : ℝ)) {Z : ℝ}
    (hZ : 0 ≤ Z) : ((profileLimitMeasure hp Z).mass : ℝ) = Z := by
  change (profileLimitMeasure hp Z : Measure I).real Set.univ = Z
  rw [show (Set.univ : Set I) = Iic 1 by
    ext x
    simp only [Set.mem_univ, Set.mem_Iic, true_iff]
    exact x.2.2]
  rw [profileLimitMeasure_real_Iic hp hZ]
  simp

lemma empiricalPoint_injective {m : ℕ} (hm : m ≠ 0) :
    Function.Injective (@empiricalPoint m) := by
  intro j k hjk
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_ne_zero hm
  have hval := congrArg Subtype.val hjk
  change ((j.1 + 1 : ℝ) / (m : ℝ)) = ((k.1 + 1 : ℝ) / (m : ℝ)) at hval
  field_simp [ne_of_gt hmpos] at hval
  apply Fin.ext
  have hnats : j.1 + 1 = k.1 + 1 := by exact_mod_cast hval
  omega

/-- A fixed singleton carries at most one empirical atom. -/
lemma empiricalMeasure_real_singleton_le (p : I) (m : ℕ) (a : I) (ω : FullPath) :
    (empiricalMeasure p m ω : Measure I).real {a} ≤ ((m : ℝ) ^ (p : ℝ))⁻¹ := by
  classical
  rw [empiricalMeasure_real_apply p m ω (measurableSet_singleton a)]
  by_cases hm : m = 0
  · subst m
    simp
    exact Real.rpow_nonneg le_rfl _
  by_cases ha : ∃ j : Fin m, empiricalPoint j = a
  · obtain ⟨j, hj⟩ := ha
    rw [Finset.sum_eq_single j]
    · simp only [Set.mem_singleton_iff, hj, if_pos rfl]
      apply mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      exact_mod_cast stepBit_le_one (ω j)
    · intro k hk hkj
      have hne : empiricalPoint k ≠ a := by
        intro hka
        apply hkj
        apply empiricalPoint_injective hm
        rw [hka, hj]
      simp [Set.mem_singleton_iff, hne]
    · intro hj'
      exact (hj' (Finset.mem_univ j)).elim
  · push_neg at ha
    simp only [Set.mem_singleton_iff, ha, if_false, Finset.sum_const_zero]
    positivity

lemma tendsto_empiricalWeight_inv {p : I} (hp : 0 < (p : ℝ)) :
    Tendsto (fun m : ℕ => ((m : ℝ) ^ (p : ℝ))⁻¹) atTop (𝓝 0) := by
  have h := (((tendsto_rpow_atTop hp).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop)
  change Tendsto (fun m : ℕ => ((m : ℝ) ^ (p : ℝ))⁻¹) atTop (𝓝 0) at h
  exact h

lemma tendsto_empiricalMeasure_real_singleton {p : I} (hp : 0 < (p : ℝ))
    (a : I) (ω : FullPath) :
    Tendsto (fun m => (empiricalMeasure p m ω : Measure I).real {a}) atTop (𝓝 0) := by
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun m => empiricalMeasure_real_singleton_le p m a ω) (tendsto_empiricalWeight_inv hp)

/-- The atom correction expressing a closed interval by two cumulative masses. -/
lemma measureReal_Icc_eq_sub_add_singleton {μ : Measure I} [IsFiniteMeasure μ]
    {a b : I} (hab : a ≤ b) :
    μ.real (Icc a b) = μ.real (Iic b) - μ.real (Iic a) + μ.real {a} := by
  have hset : Icc a b = (Iic b \ Iic a) ∪ {a} := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_diff, Set.mem_Iic,
      Set.mem_singleton_iff, not_le]
    constructor
    · rintro ⟨hax, hxb⟩
      rcases eq_or_lt_of_le hax with rfl | hax
      · exact Or.inr rfl
      · exact Or.inl ⟨hxb, hax⟩
    · rintro (⟨hxb, hax⟩ | rfl)
      · exact ⟨hax.le, hxb⟩
      · exact ⟨le_rfl, hab⟩
  have hd : Disjoint (Iic b \ Iic a) {a} := by
    rw [Set.disjoint_left]
    intro x hx hxa
    simp only [Set.mem_diff, Set.mem_Iic, not_le, Set.mem_singleton_iff] at hx hxa
    subst x
    exact lt_irrefl a hx.2
  rw [hset, measureReal_union hd (measurableSet_singleton a),
    measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic]

lemma tendsto_empiricalMeasure_real_Icc {p : I} (hp : 0 < (p : ℝ)) {Z : ℝ}
    (hZ : 0 < Z) (ω : FullPath)
    (hprofile : ∀ s : I, Tendsto (fun m => profileMass p s m ω) atTop
      (𝓝 (Z * (s : ℝ) ^ (p : ℝ)))) {a b : I} (hab : a ≤ b) :
    Tendsto (fun m => (empiricalMeasure p m ω : Measure I).real (Icc a b)) atTop
      (𝓝 ((profileLimitMeasure hp Z : Measure I).real (Icc a b))) := by
  have hIic (s : I) : Tendsto (fun m => (empiricalMeasure p m ω : Measure I).real (Iic s))
      atTop (𝓝 ((profileLimitMeasure hp Z : Measure I).real (Iic s))) := by
    simpa only [empiricalMeasure_real_Iic, profileLimitMeasure_real_Iic hp hZ.le] using hprofile s
  rw [measureReal_Icc_eq_sub_add_singleton
    (μ := (profileLimitMeasure hp Z : Measure I)) hab]
  have hfun : (fun m => (empiricalMeasure p m ω : Measure I).real (Icc a b)) =
      fun m => (empiricalMeasure p m ω : Measure I).real (Iic b) -
        (empiricalMeasure p m ω : Measure I).real (Iic a) +
        (empiricalMeasure p m ω : Measure I).real {a} := by
    funext m
    exact measureReal_Icc_eq_sub_add_singleton hab
  rw [hfun, profileLimitMeasure_real_singleton hp hZ.le, add_zero]
  simpa only [add_zero] using
    ((hIic b).sub (hIic a)).add (tendsto_empiricalMeasure_real_singleton hp a ω)

lemma finiteMeasure_normalize_real_apply (μ : FiniteMeasure I) (hμ : μ ≠ 0) (s : Set I) :
    ((μ.normalize s : ℝ≥0) : ℝ) = (μ.mass : ℝ)⁻¹ * (μ : Measure I).real s := by
  rw [μ.normalize_eq_of_nonzero hμ s]
  simp only [NNReal.coe_mul, NNReal.coe_inv, FiniteMeasure.measureReal_eq_coe_coeFn]

/-- Deterministic weak-convergence assembly for R23.  The hypotheses are the
manuscript's cumulative-mass limits, with positive total mass. -/
lemma tendsto_empiricalMeasure_of_profileMass {p : I} (hp : 0 < (p : ℝ)) {Z : ℝ}
    (hZ : 0 < Z) (ω : FullPath)
    (hprofile : ∀ s : I, Tendsto (fun m => profileMass p s m ω) atTop
      (𝓝 (Z * (s : ℝ) ^ (p : ℝ)))) :
    Tendsto (fun m => empiricalMeasure p m ω) atTop (𝓝 (profileLimitMeasure hp Z)) := by
  have hlimmass : ((profileLimitMeasure hp Z).mass : ℝ) = Z :=
    profileLimitMeasure_mass hp hZ.le
  have hmass : Tendsto (fun m => ((empiricalMeasure p m ω).mass : ℝ)) atTop
      (𝓝 ((profileLimitMeasure hp Z).mass : ℝ)) := by
    rw [hlimmass]
    simpa [empiricalMeasure_mass] using hprofile (1 : I)
  have hmassZ : Tendsto (fun m => ((empiricalMeasure p m ω).mass : ℝ)) atTop (𝓝 Z) := by
    rwa [hlimmass] at hmass
  have hevpos : ∀ᶠ m in atTop, 0 < ((empiricalMeasure p m ω).mass : ℝ) :=
    hmassZ.eventually (eventually_gt_nhds hZ)
  have hev : ∀ᶠ m in atTop, empiricalMeasure p m ω ≠ 0 := by
    filter_upwards [hevpos] with m hm
    rw [← FiniteMeasure.mass_nonzero_iff]
    intro hm0
    have hm0real := congrArg (fun c : ℝ≥0 => (c : ℝ)) hm0
    simp only [NNReal.coe_zero] at hm0real
    linarith
  have hneLim : profileLimitMeasure hp Z ≠ 0 := by
    rw [← FiniteMeasure.mass_nonzero_iff]
    intro hm0
    have hm0real := congrArg (fun c : ℝ≥0 => (c : ℝ)) hm0
    simp only [NNReal.coe_zero] at hm0real
    rw [hlimmass] at hm0real
    exact hZ.ne' hm0real
  apply FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass
  · refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
      (isPiSystem_Icc (fun x : I => x) (fun x : I => x)) ?_ ?_ ?_
    · rintro s ⟨a, b, hab, rfl⟩
      exact measurableSet_Icc
    · intro u hu x hx
      obtain ⟨a, b, hxab, hnhds, hsub⟩ :=
        exists_Icc_mem_subset_of_mem_nhds (hu.mem_nhds hx)
      have hab : a ≤ b := Set.nonempty_Icc.1 ⟨x, hxab⟩
      exact ⟨Icc a b, ⟨a, b, hab, rfl⟩, hnhds, hsub⟩
    · rintro s ⟨a, b, hab, rfl⟩
      apply NNReal.tendsto_coe.mp
      have hIcc := tendsto_empiricalMeasure_real_Icc hp hZ ω hprofile hab
      have hden : ((profileLimitMeasure hp Z).mass : ℝ) ≠ 0 := by
        rw [hlimmass]
        exact hZ.ne'
      have hlim := (hmass.inv₀ hden).mul hIcc
      rw [finiteMeasure_normalize_real_apply _ hneLim]
      apply hlim.congr'
      filter_upwards [hev] with m hm
      exact (finiteMeasure_normalize_real_apply _ hm _).symm
  · exact NNReal.tendsto_coe.mp hmass

lemma tendsto_profileMass_zero {p : I} (hp : 0 < (p : ℝ)) (ω : FullPath) :
    Tendsto (fun m => profileMass p 0 m ω) atTop
      (𝓝 (fullLimit p ω * (0 : ℝ) ^ (p : ℝ))) := by
  simp [profileMass, fullCountAt, Real.zero_rpow (ne_of_gt hp)]

/-- Pathwise R23 empirical weak convergence from the normalized-prefix limit. -/
lemma tendsto_empiricalMeasure_of_tendsto_prefixCount {p : I} (hp : 0 < (p : ℝ))
    {ω : FullPath}
    (hU : Tendsto (fun n => (prefixCount n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (p : ℝ))
      atTop (𝓝 (fullLimit p ω))) (hZ : 0 < fullLimit p ω) :
    Tendsto (fun m => empiricalMeasure p m ω) atTop
      (𝓝 (profileLimitMeasure hp (fullLimit p ω))) := by
  apply tendsto_empiricalMeasure_of_profileMass hp hZ ω
  intro s
  by_cases hs : s = 0
  · subst s
    exact tendsto_profileMass_zero hp ω
  · have hspos : (0 : ℝ) < s := by
      apply lt_of_le_of_ne s.2.1
      intro hzero
      apply hs
      apply Subtype.ext
      exact hzero.symm
    exact tendsto_profileMass_of_tendsto hp hspos ω hU

/-- R23, equation `eq:empirical`: almost surely, the actual full-history
weighted empirical measures converge weakly as finite measures on `[0,1]` to
`fullLimit * p s^(p-1) ds`. -/
lemma ae_tendsto_empiricalMeasure {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂fullMeasure p, Tendsto (fun m => empiricalMeasure p m ω) atTop
      (𝓝 (profileLimitMeasure hp₀ (fullLimit p ω))) := by
  filter_upwards [ae_tendsto_prefixCount_div_rpow hp₀ hp₁, ae_fullLimit_pos hp₀ hp₁]
    with ω hU hZ
  exact tendsto_empiricalMeasure_of_tendsto_prefixCount hp₀ hU hZ

end Berw
