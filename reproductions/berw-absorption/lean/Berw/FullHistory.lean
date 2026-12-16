import Berw.GammaRatio

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder

namespace Berw

/-- A full-memory path in zero-based coordinates: `ω n` is the manuscript's
`Y_{n+1}`. -/
abbrev FullPath := ℕ → Bool

/-- A binary step as a natural number. -/
def stepBit (b : Bool) : ℕ := if b then 1 else 0

/-- `prefixCount n ω = Σ_{j=1}^{n+1} Y_j`. -/
def prefixCount (n : ℕ) (ω : FullPath) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), stepBit (ω j)

lemma stepBit_le_one (b : Bool) : stepBit b ≤ 1 := by
  cases b <;> simp [stepBit]

lemma prefixCount_le (n : ℕ) (ω : FullPath) : prefixCount n ω ≤ n + 1 := by
  unfold prefixCount
  calc
    (∑ j ∈ Finset.range (n + 1), stepBit (ω j)) ≤
        ∑ _j ∈ Finset.range (n + 1), 1 := by
      exact Finset.sum_le_sum fun j _hj => stepBit_le_one (ω j)
    _ = n + 1 := by simp

lemma prefixCount_zero (ω : FullPath) : prefixCount 0 ω = stepBit (ω 0) := by
  simp [prefixCount]

lemma prefixCount_succ (n : ℕ) (ω : FullPath) :
    prefixCount (n + 1) ω = prefixCount n ω + stepBit (ω (n + 1)) := by
  simp only [prefixCount, Nat.add_assoc]
  rw [show n + 1 + 1 = (n + 1) + 1 by rfl, Finset.sum_range_succ]

/-- Extend a finite history arbitrarily after its last coordinate. -/
def extendPast (n : ℕ) (x : Π i : Finset.Iic n, Bool) : FullPath :=
  fun j => if h : j ≤ n then x ⟨j, by simpa using h⟩ else false

lemma prefixCount_extendPast_frestrictLe (n : ℕ) (ω : FullPath) :
    prefixCount n (extendPast n (frestrictLe n ω)) = prefixCount n ω := by
  unfold prefixCount
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by
    have : j < n + 1 := Finset.mem_range.1 hj
    omega
  simp [extendPast, stepBit, frestrictLe_apply, hjn]

/-- The actual BERW success probability after a finite history.  Its bounds
are proved from `0 ≤ p ≤ 1` and the prefix-count bound. -/
noncomputable def historySuccess (p : I) (n : ℕ) (x : Π i : Finset.Iic n, Bool) : I :=
  ⟨p * ((prefixCount n (extendPast n x) : ℝ) / (n + 1 : ℝ)), by
    apply unitInterval.mul_mem p.2
    apply unitInterval.div_mem (Nat.cast_nonneg _) (by positivity)
    have h := prefixCount_le n (extendPast n x)
    exact_mod_cast h⟩

lemma historySuccess_frestrictLe (p : I) (n : ℕ) (ω : FullPath) :
    (historySuccess p n (frestrictLe n ω) : ℝ) =
      p * ((prefixCount n ω : ℝ) / (n + 1 : ℝ)) := by
  simp only [historySuccess, prefixCount_extendPast_frestrictLe]

/-- The time-inhomogeneous next-step kernel for the full-memory walk. -/
noncomputable def fullKernel (p : I) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, Bool) Bool :=
  ⟨fun x => Ber(true, false, historySuccess p n x), measurable_of_countable _⟩

instance (p : I) (n : ℕ) : IsMarkovKernel (fullKernel p n) := by
  refine ⟨fun x => ?_⟩
  change IsProbabilityMeasure Ber(true, false, historySuccess p n x)
  infer_instance

/-- The Ionescu--Tulcea probability law of the genuine full-memory BERW,
started with the deterministic first step one. -/
noncomputable def fullMeasure (p : I) : Measure FullPath :=
  Kernel.trajMeasure (Measure.dirac true) (fullKernel p)

instance (p : I) : IsProbabilityMeasure (fullMeasure p) := by
  unfold fullMeasure
  infer_instance

/-- The canonical full-history filtration. -/
def fullFiltration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace FullPath) :=
  Filtration.piLE

lemma fullFiltration_apply (n : ℕ) :
    fullFiltration n = MeasurableSpace.comap (frestrictLe n) MeasurableSpace.pi := by
  exact Filtration.piLE_eq_comap_frestrictLe n

lemma integral_stepBit_historySuccess (p : I) (n : ℕ)
    (x : Π i : Finset.Iic n, Bool) :
    ∫ b, (stepBit b : ℝ) ∂Ber(true, false, historySuccess p n x) =
      (historySuccess p n x : ℝ) := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp [stepBit]


lemma measurable_past (n : ℕ) :
    Measurable (frestrictLe n : FullPath → (Π i : Finset.Iic n, Bool)) :=
  measurable_frestrictLe n

lemma measurable_stepBit_eval (n : ℕ) :
    Measurable (fun ω : FullPath => (stepBit (ω n) : ℝ)) := by
  exact (measurable_of_countable (fun b : Bool => (stepBit b : ℝ))).comp
    (measurable_pi_apply n)

lemma condDistrib_fullMeasure (p : I) (n : ℕ) :
    (fun ω => condDistrib (fun x : FullPath => x (n + 1)) (frestrictLe n)
      (fullMeasure p) (frestrictLe n ω)) =ᵐ[fullMeasure p]
      (fun ω => fullKernel p n (frestrictLe n ω)) := by
  let μ : Measure FullPath :=
    Kernel.trajMeasure (Measure.dirac true) (fullKernel p)
  have hcd : condDistrib (fun x : FullPath => x (n + 1)) (frestrictLe n) μ
      =ᵐ[μ.map (frestrictLe n)] fullKernel p n :=
    Kernel.condDistrib_trajMeasure
  have h : (fun ω => condDistrib (fun x : FullPath => x (n + 1)) (frestrictLe n) μ
      (frestrictLe n ω)) =ᵐ[μ] (fun ω => fullKernel p n (frestrictLe n ω)) :=
    ae_of_ae_map (measurable_past n).aemeasurable hcd
  exact h

lemma integrable_stepBit_eval (p : I) (n : ℕ) :
    Integrable (fun ω : FullPath => (stepBit (ω n) : ℝ)) (fullMeasure p) := by
  apply MemLp.integrable (q := 1) le_rfl
  apply MemLp.of_bound (measurable_stepBit_eval n).aestronglyMeasurable 1
  filter_upwards with ω
  cases ω n <;> simp [stepBit]

/-- The actual full-history conditional Bernoulli mean. -/
lemma condExp_stepBit (p : I) (n : ℕ) :
    (fullMeasure p)[fun ω => (stepBit (ω (n + 1)) : ℝ) | fullFiltration n]
      =ᵐ[fullMeasure p]
      fun ω => p * ((prefixCount n ω : ℝ) / (n + 1 : ℝ)) := by
  have hmeas : StronglyMeasurable (fun b : Bool => (stepBit b : ℝ)) :=
    (measurable_of_countable _).stronglyMeasurable
  have hcond := ProbabilityTheory.condExp_ae_eq_integral_condDistrib
    (α := FullPath) (β := Π i : Finset.Iic n, Bool) (Ω := Bool)
    (μ := fullMeasure p) (X := frestrictLe n) (Y := fun ω : FullPath => ω (n + 1))
    (f := fun b : Bool => (stepBit b : ℝ))
    (measurable_past n) (measurable_pi_apply _).aemeasurable hmeas
    (integrable_stepBit_eval p (n + 1))
  rw [← fullFiltration_apply] at hcond
  filter_upwards [hcond, condDistrib_fullMeasure p n] with ω hω hkernel
  rw [hω, hkernel]
  change (∫ b, (stepBit b : ℝ) ∂Ber(true, false, historySuccess p n (frestrictLe n ω))) = _
  rw [integral_stepBit_historySuccess, historySuccess_frestrictLe]


lemma map_past_zero (p : I) :
    (fullMeasure p).map (frestrictLe 0) =
      Measure.dirac (fun _i : Finset.Iic 0 => true) := by
  rw [fullMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_dirac]
  congr 1

lemma map_initial_step (p : I) :
    (fullMeasure p).map (fun ω => ω 0) = Measure.dirac true := by
  let e : (Π _i : Finset.Iic 0, Bool) → Bool := fun x => x ⟨0, by simp⟩
  calc
    (fullMeasure p).map (fun ω => ω 0) = ((fullMeasure p).map (frestrictLe 0)).map e := by
      rw [Measure.map_map (measurable_pi_apply _) (measurable_past 0)]
      rfl
    _ = Measure.dirac true := by rw [map_past_zero, Measure.map_dirac]

lemma initial_step_ae (p : I) : ∀ᵐ ω ∂fullMeasure p, ω 0 = true := by
  rw [ae_iff]
  have h := congrArg (fun ν : Measure Bool => ν {false}) (map_initial_step p)
  rw [Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton false)] at h
  have hset : {a : FullPath | ¬a 0 = true} = (fun ω : FullPath => ω 0) ⁻¹' {false} := by
    ext ω
    simp
  rw [hset]
  simpa using h

lemma prefixCount_pos_ae (p : I) (n : ℕ) :
    ∀ᵐ ω ∂fullMeasure p, 1 ≤ prefixCount n ω := by
  filter_upwards [initial_step_ae p] with ω hω
  have hmem : 0 ∈ Finset.range (n + 1) := by simp
  have hbit : stepBit (ω 0) = 1 := by simp [stepBit, hω]
  have hle := Finset.single_le_sum (f := fun j => stepBit (ω j))
    (fun j _hj => Nat.zero_le _) hmem
  rw [hbit] at hle
  exact hle


/-- The next value of `initialH`, as a function of the finite history and
its next binary coordinate. -/
noncomputable def initialHAfter (t : ℝ) (n : ℕ)
    (z : (Π i : Finset.Iic n, Bool) × Bool) : ℝ :=
  initialH t (prefixCount n (extendPast n z.1) + stepBit z.2)

lemma initialHAfter_apply_path (t : ℝ) (n : ℕ) (ω : FullPath) :
    initialHAfter t n (frestrictLe n ω, ω (n + 1)) =
      initialH t (prefixCount (n + 1) ω) := by
  simp [initialHAfter, prefixCount_succ, prefixCount_extendPast_frestrictLe]

lemma integrable_initialHAfter (p : I) (t : ℝ) (n : ℕ) :
    Integrable (fun ω => initialHAfter t n (frestrictLe n ω, ω (n + 1)))
      (fullMeasure p) := by
  apply MemLp.integrable (q := 1) le_rfl
  let C : ℝ := ∑ k ∈ Finset.range (n + 3), ‖initialH t k‖
  apply MemLp.of_bound ((measurable_of_countable (initialHAfter t n)).comp
    ((measurable_past n).prodMk (measurable_pi_apply (n + 1)))).aestronglyMeasurable C
  filter_upwards with ω
  let k := prefixCount n (extendPast n (frestrictLe n ω)) + stepBit (ω (n + 1))
  have hk : k < n + 3 := by
    have h₁ := prefixCount_le n (extendPast n (frestrictLe n ω))
    have h₂ := stepBit_le_one (ω (n + 1))
    dsimp [k]
    omega
  change ‖initialH t k‖ ≤ C
  exact Finset.single_le_sum (fun j _hj => norm_nonneg (initialH t j))
    (Finset.mem_range.2 hk)

set_option maxHeartbeats 400000 in
/-- R23's conditional-expectation recursion for the actual full-history BERW,
at every real order `t > -1`. -/
lemma condExp_initialH (p : I) {t : ℝ} (ht : -1 < t) (n : ℕ) :
    (fullMeasure p)[fun ω => initialH t (prefixCount (n + 1) ω) | fullFiltration n]
      =ᵐ[fullMeasure p]
      fun ω => (1 + (p : ℝ) * t / (n + 1 : ℝ)) * initialH t (prefixCount n ω) := by
  have hcond := ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib
    (α := FullPath) (β := Π i : Finset.Iic n, Bool) (Ω := Bool) (F := ℝ)
    (μ := fullMeasure p) (X := frestrictLe n) (Y := fun ω : FullPath => ω (n + 1))
    (f := initialHAfter t n) (measurable_past n) (measurable_pi_apply _).aemeasurable
    (measurable_of_countable _).stronglyMeasurable (integrable_initialHAfter p t n)
  have hpath (ω : FullPath) := initialHAfter_apply_path t n ω
  simp only [hpath] at hcond
  rw [← fullFiltration_apply] at hcond
  filter_upwards [hcond, condDistrib_fullMeasure p n, prefixCount_pos_ae p n]
    with ω hω hkernel hk
  rw [hω, hkernel]
  change (∫ y, initialH t (prefixCount n (extendPast n (frestrictLe n ω)) + stepBit y)
    ∂Ber(true, false, historySuccess p n (frestrictLe n ω))) = _
  rw [prefixCount_extendPast_frestrictLe, ProbabilityTheory.integral_bernoulliMeasure,
    historySuccess_frestrictLe]
  have hkpos : (0 : ℝ) < prefixCount n ω := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [stepBit, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, add_zero, smul_eq_mul]
  rw [initialH_succ ht hk]
  field_simp
  ring

end Berw
