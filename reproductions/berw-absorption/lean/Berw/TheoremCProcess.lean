import Berw.Window

/-!
# Actual BERW disappearance paths for Theorem C

The integrated `trajectory` is a sequence of one-time PMF marginals. This file
adds the pathwise extinction times used by the marked disappearance process.
The update hypothesis is exactly the labelled BERW update from `Berw.Window`;
no independence or asymptotic estimate is assumed.
-/

namespace Berw

open scoped BigOperators
open MeasureTheory Set

set_option autoImplicit false

/-- First extinction time of a labelled family on a chronological window path.
The value `⊤` means that the family never becomes empty. -/
noncomputable def familyDeath {m : ℕ} {ι : Type*} [DecidableEq ι]
    (η : ℕ → Window (m + 1) ι) (i : ι) : WithTop ℕ :=
  MeasureTheory.hittingAfter
    (fun n (η : ℕ → Window (m + 1) ι) => familyCount (η n) i) {0} 0 η

/-- First absorption time of the total population on a chronological window
path. The value `⊤` means that absorption never occurs. -/
noncomputable def absorptionTime {m : ℕ} {ι : Type*}
    (η : ℕ → Window (m + 1) ι) : WithTop ℕ :=
  MeasureTheory.hittingAfter
    (fun n (η : ℕ → Window (m + 1) ι) => occupancy (η n)) {0} 0 η

/-- The actual BERW update relation, with selection preceding deletion. -/
def IsBERWPath {m : ℕ} {ι : Type*} (η : ℕ → Window (m + 1) ι) : Prop :=
  ∀ n, ∃ c, η (n + 1) = advance (η n) c

lemma familyCount_eq_zero_iff {m : ℕ} {ι : Type*} [DecidableEq ι]
    (η : Window m ι) (i : ι) :
    familyCount η i = 0 ↔ ∀ j, η j ≠ some i := by
  classical
  simp [familyCount]

lemma familyCount_advance_eq_zero {m : ℕ} {ι : Type*} [DecidableEq ι]
    (η : Window (m + 1) ι) (c : Option (Fin (m + 1))) (i : ι)
    (hi : familyCount η i = 0) : familyCount (advance η c) i = 0 := by
  rw [familyCount_eq_zero_iff] at hi ⊢
  exact not_mem_advance η c hi

/-- A family absent at time `n` remains absent at every later time. -/
lemma familyCount_eq_zero_of_le {m : ℕ} {ι : Type*} [DecidableEq ι]
    {η : ℕ → Window (m + 1) ι} (hη : IsBERWPath η) (i : ι)
    {n : ℕ} (hn : familyCount (η n) i = 0) {k : ℕ} (hnk : n ≤ k) :
    familyCount (η k) i = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hn
  | succ k hnk ih =>
      obtain ⟨c, hc⟩ := hη k
      rw [hc]
      exact familyCount_advance_eq_zero _ _ _ ih

/-- **Finite-time timeline identity.** On an actual BERW path, the extinction
time is at most `n` exactly when the family count at `n` is zero. -/
lemma familyDeath_le_nat_iff {m : ℕ} {ι : Type*} [DecidableEq ι]
    {η : ℕ → Window (m + 1) ι} (hη : IsBERWPath η) (i : ι) (n : ℕ) :
    familyDeath η i ≤ (n : WithTop ℕ) ↔ familyCount (η n) i = 0 := by
  change MeasureTheory.hittingAfter
    (fun n (η : ℕ → Window (m + 1) ι) => familyCount (η n) i) {0} ⊥ η ≤
      (n : WithTop ℕ) ↔ _
  calc
    _ ↔ ∃ j ≤ n, familyCount (η j) i ∈ ({0} : Set ℕ) :=
      MeasureTheory.hittingAfter_bot_le_iff
    _ ↔ familyCount (η n) i = 0 := by
      constructor
      · rintro ⟨j, hj, hzero⟩
        exact familyCount_eq_zero_of_le hη i hzero hj
      · intro hn
        exact ⟨n, le_rfl, hn⟩

lemma familyCount_le_occupancy {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Window m ι) (i : ι) : familyCount η i ≤ occupancy η := by
  classical
  calc
    familyCount η i ≤ ∑ j, familyCount η j := by
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (familyCount η j))
        (Finset.mem_univ i)
    _ = occupancy η := sum_familyCount η

lemma occupancy_eq_zero_of_le {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {η : ℕ → Window (m + 1) ι} (hη : IsBERWPath η)
    {n : ℕ} (hn : occupancy (η n) = 0) {k : ℕ} (hnk : n ≤ k) :
    occupancy (η k) = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hn
  | succ k hnk ih =>
      rw [← sum_familyCount]
      apply Finset.sum_eq_zero
      intro i hi
      have hzero : familyCount (η k) i = 0 :=
        nonpos_iff_eq_zero.mp ((familyCount_le_occupancy _ _).trans_eq ih)
      exact familyCount_eq_zero_of_le hη i hzero (Nat.le_succ k)

/-- The total absorption time has the analogous exact finite-time timeline. -/
lemma absorptionTime_le_nat_iff {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {η : ℕ → Window (m + 1) ι} (hη : IsBERWPath η) (n : ℕ) :
    absorptionTime η ≤ (n : WithTop ℕ) ↔ occupancy (η n) = 0 := by
  change MeasureTheory.hittingAfter
    (fun n (η : ℕ → Window (m + 1) ι) => occupancy (η n)) {0} ⊥ η ≤
      (n : WithTop ℕ) ↔ _
  calc
    _ ↔ ∃ j ≤ n, occupancy (η j) ∈ ({0} : Set ℕ) :=
      MeasureTheory.hittingAfter_bot_le_iff
    _ ↔ occupancy (η n) = 0 := by
      constructor
      · rintro ⟨j, hj, hzero⟩
        exact occupancy_eq_zero_of_le hη hzero hj
      · intro hn
        exact ⟨n, le_rfl, hn⟩

/-- Maximum of the extended family extinction times; the empty maximum is zero,
exactly as in the manuscript. -/
noncomputable def maxFamilyDeath {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : ℕ → Window (m + 1) ι) : WithTop ℕ :=
  Finset.univ.sup fun i => familyDeath η i

/-- **Pathwise absorption decomposition, Step 3.** The total absorption time
is the maximum of the individual disappearance times. -/
theorem absorptionTime_eq_maxFamilyDeath {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {η : ℕ → Window (m + 1) ι} (hη : IsBERWPath η) :
    absorptionTime η = maxFamilyDeath η := by
  classical
  apply WithTop.eq_of_forall_le_coe_iff
  intro n
  calc
    absorptionTime η ≤ (n : WithTop ℕ) ↔ occupancy (η n) = 0 :=
      absorptionTime_le_nat_iff hη n
    _ ↔ ∀ i, familyCount (η n) i = 0 := by
      rw [← sum_familyCount]
      simpa only [Finset.mem_univ, true_implies] using
        (Finset.sum_eq_zero_iff (M := ℕ) (s := Finset.univ)
          (f := fun i => familyCount (η n) i))
    _ ↔ ∀ i, familyDeath η i ≤ (n : WithTop ℕ) := by
      exact forall_congr' fun i => (familyDeath_le_nat_iff hη i n).symm
    _ ↔ maxFamilyDeath η ≤ (n : WithTop ℕ) := by
      rw [maxFamilyDeath, Finset.sup_le_iff]
      simp

end Berw

namespace Berw

open scoped BigOperators
open MeasureTheory Set

set_option autoImplicit false

/-- Immediately before a positive absorption time exactly one individual
remains.  This uses the actual update balance and minimality of absorption. -/
lemma occupancy_eq_one_of_absorptionTime_eq_succ {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {η : ℕ → Window (m + 1) ι} (hη : IsBERWPath η) (N : ℕ)
    (hT : absorptionTime η = ((N + 1 : ℕ) : WithTop ℕ)) :
    occupancy (η N) = 1 := by
  have hnext : occupancy (η (N + 1)) = 0 :=
    (absorptionTime_le_nat_iff hη (N + 1)).mp hT.le
  have hprev : occupancy (η N) ≠ 0 := by
    intro hz
    have hle := (absorptionTime_le_nat_iff hη N).mpr hz
    rw [hT] at hle
    have : N + 1 ≤ N := by exact_mod_cast hle
    omega
  obtain ⟨c, hc⟩ := hη N
  have hb := occupancy_advance_balance (η N) c
  rw [← hc, hnext, zero_add] at hb
  have hdeleted : (if (η N 0).isSome then 1 else 0) ≤ 1 := by
    split <;> simp
  omega

lemma familyDeath_eq_succ_of_ne_zero {m : ℕ} {ι : Type*} [DecidableEq ι]
    {η : ℕ → Window (m + 1) ι} (hη : IsBERWPath η) (i : ι) (N : ℕ)
    (hprev : familyCount (η N) i ≠ 0) (hnext : familyCount (η (N + 1)) i = 0) :
    familyDeath η i = ((N + 1 : ℕ) : WithTop ℕ) := by
  have hle : familyDeath η i ≤ ((N + 1 : ℕ) : WithTop ℕ) :=
    (familyDeath_le_nat_iff hη i (N + 1)).mpr hnext
  have hnle : ¬familyDeath η i ≤ (N : WithTop ℕ) := by
    intro h
    exact hprev ((familyDeath_le_nat_iff hη i N).mp h)
  have htop : familyDeath η i ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hle
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp htop
  rw [← hd] at hle hnle ⊢
  have hdle : d ≤ N + 1 := WithTop.coe_le_coe.mp hle
  have hdnle : ¬d ≤ N := fun h => hnle (WithTop.coe_le_coe.mpr h)
  have hdN : d = N + 1 := by omega
  exact congrArg (fun n : ℕ => (n : WithTop ℕ)) hdN

/-- **Unique last label, deterministic Step 3.**  If the total population is
first absorbed at `N + 1`, exactly one label has that same extinction time.
Absence at time zero causes no extra maximizer because the absorption time is
strictly positive. -/
theorem existsUnique_familyDeath_eq_absorptionTime {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {η : ℕ → Window (m + 1) ι} (hη : IsBERWPath η) (N : ℕ)
    (hT : absorptionTime η = ((N + 1 : ℕ) : WithTop ℕ)) :
    ∃! i, familyDeath η i = absorptionTime η := by
  classical
  have hnext : occupancy (η (N + 1)) = 0 :=
    (absorptionTime_le_nat_iff hη (N + 1)).mp hT.le
  have hocc : occupancy (η N) = 1 :=
    occupancy_eq_one_of_absorptionTime_eq_succ hη N hT
  have hsum : (∑ i, familyCount (η N) i) = 1 := by
    rw [sum_familyCount, hocc]
  have hpos : 0 < ∑ i, familyCount (η N) i := by omega
  obtain ⟨i, hi, hipos⟩ := Finset.sum_pos_iff.mp hpos
  have hnext_i : familyCount (η (N + 1)) i = 0 :=
    nonpos_iff_eq_zero.mp ((familyCount_le_occupancy _ _).trans_eq hnext)
  refine ⟨i, ?_, ?_⟩
  · rw [hT]
    exact familyDeath_eq_succ_of_ne_zero hη i N (Nat.ne_of_gt hipos) hnext_i
  · intro j hj
    by_cases hji : j = i
    · exact hji
    · exfalso
      have hprevj : familyCount (η N) j ≠ 0 := by
        intro hz
        have hle := (familyDeath_le_nat_iff hη j N).mpr hz
        rw [hj, hT] at hle
        have : N + 1 ≤ N := by exact_mod_cast hle
        omega
      have hij : i ≠ j := Ne.symm hji
      have htwo : familyCount (η N) i + familyCount (η N) j ≤
          ∑ k, familyCount (η N) k := by
        have hle := Finset.sum_le_sum_of_subset
          (s := ({i, j} : Finset ι)) (t := Finset.univ)
          (f := fun k => familyCount (η N) k) (Finset.subset_univ _)
        simpa [hij] using hle
      rw [hsum] at htwo
      have hipos' : 0 < familyCount (η N) i := hipos
      have hjpos : 0 < familyCount (η N) j := Nat.zero_lt_of_ne_zero hprevj
      omega

end Berw

namespace Berw

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false

section CanonicalPath

variable {m : ℕ} {ι : Type*} [Fintype ι]

local instance optionFinPathMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance windowPathMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- The BERW transition as a Markov kernel on finite histories.  Only the last
history state is read; the other coordinates are present for Ionescu--Tulcea. -/
noncomputable def berwStepKernel (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, Window (m + 1) ι) (Window (m + 1) ι) := by
  classical
  exact Kernel.ofFunOfCountable fun x =>
    (step (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) b hb).toMeasure

instance (b : NNReal) (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    IsMarkovKernel (berwStepKernel b hb n (m := m) (ι := ι)) := by
  classical
  constructor
  intro x
  change IsProbabilityMeasure
    (step (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) b hb).toMeasure
  infer_instance

/-- The canonical infinite BERW path law, starting from a deterministic
labelled window and iterating the actual `step` kernel. -/
noncomputable def berwPathMeasure (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) :
    Measure (ℕ → Window (m + 1) ι) :=
  Kernel.trajMeasure (Measure.dirac η) (berwStepKernel b hb)

instance (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) :
    IsProbabilityMeasure (berwPathMeasure η b hb) := by
  unfold berwPathMeasure
  infer_instance

/-- Every realization of the one-step `step` law is almost surely in the range
of `advance`, so no extra update-order or inherited-label premise is needed. -/
lemma ae_step_mem_range (ξ : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) :
    ∀ᵐ ζ ∂(step ξ b hb).toMeasure, ∃ c, ζ = advance ξ c := by
  classical
  rw [step, ← PMF.toMeasure_map _ _ (measurable_of_finite _)]
  exact (ae_map_iff (measurable_of_finite _).aemeasurable
    (Set.toFinite _).measurableSet).mpr
      (Filter.Eventually.of_forall fun c => ⟨c, rfl⟩)

end CanonicalPath

end Berw

namespace Berw

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false

section CanonicalPathAE

open Preorder

variable {m : ℕ} {ι : Type*} [Fintype ι]

local instance optionFinPathAEMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance windowPathAEMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- The canonical path law is concentrated on actual BERW paths. -/
theorem ae_isBERWPath_berwPathMeasure (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) :
    ∀ᵐ ξ ∂berwPathMeasure η b hb, IsBERWPath ξ := by
  classical
  simp only [IsBERWPath]
  refine ae_all_iff.mpr fun n => ?_
  let P : (Π _i : Finset.Iic n, Window (m + 1) ι) × Window (m + 1) ι → Prop :=
    fun z => ∃ c, z.2 = advance (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩) c
  have hP : MeasurableSet {z | P z} := (Set.toFinite _).measurableSet
  have hcomp : ∀ᵐ z ∂((berwPathMeasure η b hb).map (frestrictLe n) ⊗ₘ
      berwStepKernel b hb n), P z := by
    apply Measure.ae_compProd_of_ae_ae hP
    filter_upwards [] with x
    change ∀ᵐ ζ ∂(step (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) b hb).toMeasure,
      ∃ c, ζ = advance (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) c
    exact ae_step_mem_range _ _ _
  rw [berwPathMeasure,
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure] at hcomp
  have hmapped := (ae_map_iff (by fun_prop) hP).mp hcomp
  simpa only [P, frestrictLe_apply, berwPathMeasure] using hmapped

end CanonicalPathAE

end Berw

namespace Berw

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false

section CanonicalMarginals

variable {m : ℕ} {ι : Type*} [Fintype ι]

local instance windowPathMarginalMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- Exact one-step recursion of the canonical path's time marginals. -/
lemma berwPathMeasure_succ (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    (berwPathMeasure η b hb).map (fun ξ => ξ (n + 1)) =
      (fun ξ => (step ξ b hb).toMeasure) ∘ₘ
        ((berwPathMeasure η b hb).map (fun ξ => ξ n)) := by
  classical
  let μ := berwPathMeasure η b hb
  let last : (Π _i : Finset.Iic n, Window (m + 1) ι) → Window (m + 1) ι :=
    fun x => x ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hjoint := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => Window (m + 1) ι)
    (μ₀ := Measure.dirac η) (κ := berwStepKernel b hb) (a := n)
  have hsnd : μ.map (fun ξ => ξ (n + 1)) =
      (berwStepKernel b hb n) ∘ₘ (μ.map (frestrictLe n)) := by
    calc
      μ.map (fun ξ => ξ (n + 1)) =
          (μ.map (fun ξ => (frestrictLe n ξ, ξ (n + 1)))).map Prod.snd := by
            rw [Measure.map_map measurable_snd (by fun_prop)]
            rfl
      _ = ((μ.map (frestrictLe n) ⊗ₘ berwStepKernel b hb n)).map Prod.snd := by
            exact congrArg (fun ν => ν.map Prod.snd) hjoint.symm
      _ = (berwStepKernel b hb n) ∘ₘ (μ.map (frestrictLe n)) :=
            Measure.snd_compProd _ _
  rw [hsnd]
  have hlast : (μ.map (frestrictLe n)).map last = μ.map (fun ξ => ξ n) := by
    rw [Measure.map_map (measurable_of_finite _) (by fun_prop)]
    rfl
  rw [← hlast]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (measurable_of_countable _).aemeasurable]
  calc
    (∫⁻ x, (berwStepKernel b hb n) x s ∂μ.map (frestrictLe n)) =
        ∫⁻ a, (berwStepKernel b hb n) (frestrictLe n a) s ∂μ :=
      lintegral_map (μ := μ) (Kernel.measurable_coe _ hs) (by fun_prop)
    _ = ∫⁻ a, (step (last (frestrictLe n a)) b hb).toMeasure s ∂μ := by
      rfl
    _ = ∫⁻ x, (step (last x) b hb).toMeasure s ∂μ.map (frestrictLe n) := by
      symm
      exact lintegral_map (μ := μ) (measurable_of_finite _) (by fun_prop)
    _ = ∫⁻ a, (step a b hb).toMeasure s ∂(μ.map (frestrictLe n)).map last := by
      symm
      exact lintegral_map (μ := μ.map (frestrictLe n))
        (measurable_of_finite _) (measurable_of_finite _)

end CanonicalMarginals

end Berw

namespace Berw

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false

section CanonicalMarginalIdentification

variable {m : ℕ} {ι : Type*} [Fintype ι]

local instance windowPathIdentificationMeasurableSpace (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

set_option maxHeartbeats 800000
/-- The canonical path starts at the prescribed deterministic window. -/
lemma berwPathMeasure_zero (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) :
    (berwPathMeasure η b hb).map (fun ξ => ξ 0) = Measure.dirac η := by
  classical
  let X : ℕ → Type _ := fun _ => Window (m + 1) ι
  let e := MeasurableEquiv.piUnique (fun _i : Finset.Iic 0 => Window (m + 1) ι)
  have hprefix : (berwPathMeasure η b hb).map (frestrictLe 0) =
      (Measure.dirac η).map e.symm := by
    rw [berwPathMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  calc
    (berwPathMeasure η b hb).map (fun ξ => ξ 0) =
        ((berwPathMeasure η b hb).map (frestrictLe 0)).map e := by
      rw [Measure.map_map e.measurable (by fun_prop)]
      apply congrArg (fun f : (ℕ → Window (m + 1) ι) → Window (m + 1) ι =>
        (berwPathMeasure η b hb).map f)
      funext ξ
      rfl
    _ = ((Measure.dirac η).map e.symm).map e := by rw [hprefix]
    _ = Measure.dirac η := MeasurableEquiv.map_map_symm e

/-- The PMF successor equation for `trajectory`, transported to measures. -/
lemma trajectory_toMeasure_bind_step (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    (trajectory η b hb (n + 1)).toMeasure =
      (fun ξ => (step ξ b hb).toMeasure) ∘ₘ (trajectory η b hb n).toMeasure := by
  classical
  rw [trajectory_succ]
  ext s hs
  rw [PMF.toMeasure_bind_apply _ _ s hs, tsum_fintype,
    Measure.bind_apply hs (measurable_of_countable _).aemeasurable,
    lintegral_fintype]
  apply Finset.sum_congr rfl
  intro ξ hξ
  rw [PMF.toMeasure_apply_singleton _ ξ (measurableSet_singleton ξ)]
  exact mul_comm _ _

/-- **Actual-process identification.**  Every one-time marginal of the
canonical infinite BERW path is exactly the previously integrated PMF
`trajectory`. -/
theorem berwPathMeasure_marginal (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ℕ) :
    (berwPathMeasure η b hb).map (fun ξ => ξ n) = (trajectory η b hb n).toMeasure := by
  induction n with
  | zero =>
      rw [berwPathMeasure_zero, trajectory_zero, PMF.toMeasure_pure]
  | succ n ih =>
      rw [berwPathMeasure_succ, ih, trajectory_toMeasure_bind_step]

end CanonicalMarginalIdentification

end Berw

namespace Berw

open scoped BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter Preorder

set_option autoImplicit false

section MarkedDisappearance

/-- Rescale a discrete extended extinction time to the height coordinate in
Theorem C.  Non-extinction stays at `+∞`. -/
noncomputable def rescaledDeathTime (lam memory scale : ℝ) (T : WithTop ℕ) :
    WithTop ℝ :=
  WithTop.recTopCoe ⊤
    (fun n : ℕ => ((lam * (n : ℝ) / memory - Real.log scale : ℝ) : WithTop ℝ)) T

@[simp] lemma rescaledDeathTime_top (lam memory scale : ℝ) :
    rescaledDeathTime lam memory scale ⊤ = ⊤ := rfl

@[simp] lemma rescaledDeathTime_nat (lam memory scale : ℝ) (n : ℕ) :
    rescaledDeathTime lam memory scale (n : WithTop ℕ) =
      (((lam * (n : ℝ) / memory - Real.log scale : ℝ)) : WithTop ℝ) := rfl

/-- The actual finite marked disappearance configuration on selected labels.
It is an unweighted counting measure; labels, rather than multiplicities, are
summed exactly as in Theorem C. -/
noncomputable def disappearancePointMeasure {m : ℕ} {ι β : Type*}
    [DecidableEq ι] [MeasurableSpace β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale : ℝ) : Measure (β × WithTop ℝ) :=
  ∑ i ∈ I, Measure.dirac
    (pos i, rescaledDeathTime lam memory scale (familyDeath ξ i))

/-- A continuous compactly supported test is in particular bounded and
continuous, and its integral against the finite marked configuration is the
sum over its labelled points. -/
lemma integral_disappearancePointMeasure {m : ℕ} {ι β : Type*}
    [DecidableEq ι] [MeasurableSpace β] [TopologicalSpace β]
    [OpensMeasurableSpace β] [MeasurableSingletonClass β]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (pos : ι → β)
    (lam memory scale : ℝ) (g : (β × WithTop ℝ) →ᵇ ℝ) :
    (∫ z, g z ∂disappearancePointMeasure ξ I pos lam memory scale) =
      ∑ i ∈ I, g (pos i, rescaledDeathTime lam memory scale (familyDeath ξ i)) := by
  classical
  unfold disappearancePointMeasure
  rw [integral_finsetSum_measure]
  · simp
  · intro i hi
    exact g.integrable _

/-- Labels still alive at a finite deadline.  This is the count of marked
points above the corresponding fully rescaled height, before rescaling. -/
def survivorsAt {m : ℕ} {ι : Type*} [DecidableEq ι]
    (ξ : ℕ → Window (m + 1) ι) (I : Finset ι) (n : ℕ) : Finset ι :=
  I.filter fun i => familyCount (ξ n) i ≠ 0

/-- The compact-time count uses the actual extinction time, not a separately
assumed extinction convention. -/
lemma mem_survivorsAt_iff {m : ℕ} {ι : Type*} [DecidableEq ι]
    {ξ : ℕ → Window (m + 1) ι} (hξ : IsBERWPath ξ) (I : Finset ι)
    (n : ℕ) (i : ι) :
    i ∈ survivorsAt ξ I n ↔ i ∈ I ∧ (n : WithTop ℕ) < familyDeath ξ i := by
  simp only [survivorsAt, Finset.mem_filter]
  rw [← not_le, familyDeath_le_nat_iff hξ]

/-- Active labels in the initial labelled binary window. -/
def initialActiveLabels {m : ℕ} (η : Fin (m + 1) → Bool) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun i => η i

lemma survivorsAt_initialWindow {m : ℕ} (η : Fin (m + 1) → Bool) :
    survivorsAt (fun _ : ℕ => initialWindow η) Finset.univ 0 = initialActiveLabels η := by
  classical
  ext i
  simp [survivorsAt, initialActiveLabels, familyCount_initialWindow]

end MarkedDisappearance

end Berw
