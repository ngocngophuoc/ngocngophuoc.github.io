import Berw.ObservationPGF

/-!
# Joint generating functions at distinct observation times

The observation-augmented trajectory below retains the family counts observed
in the past.  At time `s`, counts with deadline `n i = s` are recorded from
the current window and the physical BERW update is then taken.  Consequently
the last marginal contains the actual joint observation product, while the
first marginal is the original `trajectory`.
-/

namespace Berw

open MeasureTheory Set
open scoped BigOperators

local instance optionFinMeasurableSpaceMulti (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance windowMeasurableSpaceMulti (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

local instance observationStateMeasurableSpaceMulti (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window (m + 1) ι × (ι → Fin (m + 2))) := ⊤

/-- Observations strictly before the current time, together with the current
physical window. -/
abbrev ObservationState (m : ℕ) (ι : Type*) :=
  Window (m + 1) ι × (ι → Fin (m + 2))

lemma familyCount_le {m : ℕ} {ι : Type*} [DecidableEq ι]
    (ξ : Window m ι) (i : ι) : familyCount ξ i ≤ m := by
  classical
  unfold familyCount
  calc
    (∑ j, if ξ j = some i then 1 else 0) ≤ ∑ _j : Fin m, 1 := by
      apply Finset.sum_le_sum
      intro j _hj
      split <;> simp
    _ = m := by simp

/-- Record all observations whose deadline is the current time.  A count is
read by the past product only after its deadline, so replacement gives an
exact multiplicative update without any trajectory invariant. -/
def recordCounts {m : ℕ} {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (s : ℕ)
    (counts : ι → Fin (m + 2)) (ξ : Window (m + 1) ι) : ι → Fin (m + 2) :=
  fun i => if n i = s then ⟨familyCount ξ i, by
    have h := familyCount_le ξ i
    omega⟩ else counts i

/-- One actual BERW update after recording the observations due at `s`. -/
noncomputable def observationStep {m : ℕ} {ι : Type*} [DecidableEq ι]
    (n : ι → ℕ) (s : ℕ) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (st : ObservationState m ι) :
    PMF (ObservationState m ι) :=
  (step st.1 b hb).map (fun ξ => (ξ, recordCounts n s st.2 st.1))

/-- Finite observation-augmented process driven only by the actual BERW
kernel. -/
noncomputable def observationTrajectory {m : ℕ} {ι : Type*} [DecidableEq ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) :
    ℕ → PMF (ObservationState m ι)
  | 0 => PMF.pure (η, fun _ => 0)
  | s + 1 => (observationTrajectory η b hb n s).bind (observationStep n s b hb)

@[simp] lemma observationTrajectory_zero {m : ℕ} {ι : Type*} [DecidableEq ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) :
    observationTrajectory η b hb n 0 = PMF.pure (η, fun _ => 0) := rfl

@[simp] lemma observationTrajectory_succ {m : ℕ} {ι : Type*} [DecidableEq ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) (s : ℕ) :
    observationTrajectory η b hb n (s + 1) =
      (observationTrajectory η b hb n s).bind (observationStep n s b hb) := rfl

/-- Product of the factors already observed. -/
noncomputable def pastObservationProduct {m : ℕ} {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (z : ι → ℝ) (s : ℕ) (counts : ι → Fin (m + 2)) : ℝ :=
  ∏ i, if n i < s then z i ^ (counts i).val else 1

/-- Product observed at the current deadline. -/
noncomputable def dueObservationProduct {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) : ℝ :=
  ∏ i, if n i = s then z i ^ familyCount ξ i else 1

/-- Independent-family product for all observations not yet recorded,
including those due at the current time (where `Phi 0` is the monomial). -/
noncomputable def independentRemaining {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) : ℝ :=
  ∏ i, ∏ j, if s ≤ n i ∧ ξ j = some i then
    Phi b (m + 1) (n i - s) (j.val + 1) (z i) else 1

/-- Independent-family product for deadlines strictly after `s`. -/
noncomputable def futureRemaining {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) : ℝ :=
  ∏ i, ∏ j, if s < n i ∧ ξ j = some i then
    Phi b (m + 1) (n i - s) (j.val + 1) (z i) else 1

/-- Parent factors after one lifetime reduction, before the physical BERW
update. -/
noncomputable def reducedFuture {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) : ℝ :=
  ∏ i, ∏ j, if s < n i ∧ ξ j = some i then
    Phi b (m + 1) (n i - s - 1) j.val (z i) else 1

/-- Potential-newborn weight attached to one physical labelled entry. -/
noncomputable def entryWeight {m : ℕ} {ι : Type*} [DecidableEq ι]
    (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ) (i : ι) (j : Fin (m + 1))
    (ξ : Window (m + 1) ι) : ℝ :=
  if s < n i ∧ ξ j = some i then
    newbornWeight (m := m) b (n i - s - 1) (z i) else 0

/-- The exact activity `U_s` in the distinct-time comparison. -/
noncomputable def observationActivity {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) : ℝ :=
  ∑ i, ∑ j, entryWeight b n z s i j ξ

/-- The functional whose expectations telescope to the joint PGF. -/
noncomputable def observationFunctional {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (st : ObservationState m ι) : ℝ :=
  pastObservationProduct n z s st.2 * independentRemaining b n z s st.1

/-- Independent-family product attached to one label. -/
noncomputable def labelRemaining {m : ℕ} {ι : Type*} [DecidableEq ι]
    (b : ℝ) (k : ℕ) (z : ℝ) (i : ι) (ξ : Window (m + 1) ι) : ℝ :=
  ∏ j, if ξ j = some i then Phi b (m + 1) k (j.val + 1) z else 1

/-- Lifetime-reduced product attached to one label. -/
noncomputable def labelReduced {m : ℕ} {ι : Type*} [DecidableEq ι]
    (b : ℝ) (k : ℕ) (z : ℝ) (i : ι) (ξ : Window (m + 1) ι) : ℝ :=
  ∏ j, if ξ j = some i then Phi b (m + 1) k j.val z else 1

lemma labelRemaining_time_zero {m : ℕ} {ι : Type*} [DecidableEq ι]
    (b : ℝ) (z : ℝ) (i : ι) (ξ : Window (m + 1) ι) :
    labelRemaining b 0 z i ξ = z ^ familyCount ξ i := by
  classical
  unfold labelRemaining familyCount
  rw [← Finset.prod_pow_eq_pow_sum Finset.univ
    (fun j => if ξ j = some i then 1 else 0) z]
  apply Finset.prod_congr rfl
  intro j _hj
  by_cases h : ξ j = some i <;> simp [h, Phi_time_zero]

lemma labelRemaining_advance {m : ℕ} {ι : Type*} [DecidableEq ι]
    (b : ℝ) (k : ℕ) (z : ℝ) (i : ι) (ξ : Window (m + 1) ι)
    (c : Option (Fin (m + 1))) :
    labelRemaining b k z i (advance ξ c) = labelReduced b k z i ξ *
      (if copiedLabel ξ c = some i then Phi b (m + 1) k (m + 1) z else 1) := by
  classical
  unfold labelRemaining labelReduced
  conv_lhs => rw [Fin.prod_univ_castSucc]
  conv_rhs => rw [Fin.prod_univ_succ]
  simp only [advance, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.coe_castSucc, Fin.val_zero, Fin.val_succ, Fin.val_last]
  simp

lemma labelRemaining_succ {m : ℕ} {ι : Type*} [DecidableEq ι] {b : ℝ}
    (hb : 0 ≤ b) (k : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (i : ι) (ξ : Window (m + 1) ι) :
    labelRemaining b (k + 1) z i ξ = labelReduced b k z i ξ *
      ∏ j, (if ξ j = some i then
        (1 + newbornWeight (m := m) b k z)⁻¹ else 1) := by
  classical
  unfold labelRemaining labelReduced
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _hj
  by_cases h : ξ j = some i
  · simp only [h, ↓reduceIte]
    rw [Phi_recursion hb (m + 1) k (j.val + 1) (by omega) hz₀ hz₁]
    simp only [Nat.add_sub_cancel]
    unfold newbornWeight
    ring
  · simp [h]

lemma pastObservationProduct_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    (n : ι → ℕ) {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (s : ℕ)
    (counts : ι → Fin (m + 2)) : 0 ≤ pastObservationProduct n z s counts := by
  classical
  apply Finset.prod_nonneg
  intro i _hi
  by_cases h : n i < s <;> simp [h, pow_nonneg (hz i)]

lemma pastObservationProduct_le_one {m : ℕ} {ι : Type*} [Fintype ι]
    (n : ι → ℕ) {z : ι → ℝ} (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (s : ℕ) (counts : ι → Fin (m + 2)) : pastObservationProduct n z s counts ≤ 1 := by
  classical
  apply Finset.prod_le_one
  · intro i _hi
    by_cases h : n i < s <;> simp [h, pow_nonneg (hz₀ i)]
  · intro i _hi
    by_cases h : n i < s <;> simp [h, pow_le_one₀ (hz₀ i) (hz₁ i)]

lemma dueObservationProduct_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i)
    (s : ℕ) (ξ : Window (m + 1) ι) :
    0 ≤ dueObservationProduct n z s ξ := by
  classical
  apply Finset.prod_nonneg
  intro i _hi
  by_cases h : n i = s <;> simp [h, pow_nonneg (hz i)]

lemma dueObservationProduct_le_one {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (s : ℕ) (ξ : Window (m + 1) ι) :
    dueObservationProduct n z s ξ ≤ 1 := by
  classical
  apply Finset.prod_le_one
  · intro i _hi
    by_cases h : n i = s <;> simp [h, pow_nonneg (hz₀ i)]
  · intro i _hi
    by_cases h : n i = s <;> simp [h, pow_le_one₀ (hz₀ i) (hz₁ i)]

lemma labelReduced_nonneg {m : ℕ} {ι : Type*} [DecidableEq ι] {b : ℝ}
    (hb : 0 ≤ b) (k : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (i : ι) (ξ : Window (m + 1) ι) : 0 ≤ labelReduced b k z i ξ := by
  classical
  apply Finset.prod_nonneg
  intro j _hj
  by_cases h : ξ j = some i
  · simp [h, (Phi_mem_Icc hb (Nat.succ_pos m) k j.val hz₀ hz₁).1]
  · simp [h]

lemma labelReduced_le_one {m : ℕ} {ι : Type*} [DecidableEq ι] {b : ℝ}
    (hb : 0 ≤ b) (k : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (i : ι) (ξ : Window (m + 1) ι) : labelReduced b k z i ξ ≤ 1 := by
  classical
  apply Finset.prod_le_one
  · intro j _hj
    by_cases h : ξ j = some i
    · simp [h, (Phi_mem_Icc hb (Nat.succ_pos m) k j.val hz₀ hz₁).1]
    · simp [h]
  · intro j _hj
    by_cases h : ξ j = some i
    · simp [h, (Phi_mem_Icc hb (Nat.succ_pos m) k j.val hz₀ hz₁).2]
    · simp [h]

end Berw

namespace Berw

/-- Newborn factors after a particular physical parent choice. -/
noncomputable def newbornProduct {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) (c : Option (Fin (m + 1))) : ℝ :=
  ∏ i, if s < n i ∧ copiedLabel ξ c = some i then
    Phi b (m + 1) (n i - s - 1) (m + 1) (z i) else 1

/-- Reciprocal birth factors indexed by all physical labelled entries. -/
noncomputable def birthInverseProduct {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) : ℝ :=
  ∏ i, ∏ j, (1 + entryWeight b n z s i j ξ)⁻¹

lemma independentRemaining_eq_prod_label {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) :
    independentRemaining b n z s ξ =
      ∏ i, if s ≤ n i then labelRemaining b (n i - s) (z i) i ξ else 1 := by
  classical
  unfold independentRemaining
  apply Finset.prod_congr rfl
  intro i _hi
  by_cases h : s ≤ n i
  · have hcast : ((n i : ℤ) - (s : ℤ)) = ((n i - s : ℕ) : ℤ) := by omega
    simp only [h, ↓reduceIte, true_and]
    unfold labelRemaining
    apply Finset.prod_congr rfl
    intro j _hj
    by_cases hj : ξ j = some i <;> simp only [hj, ↓reduceIte]
    rw [hcast]
  · simp [h, labelRemaining]

lemma futureRemaining_eq_prod_label {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) :
    futureRemaining b n z s ξ =
      ∏ i, if s < n i then labelRemaining b (n i - s) (z i) i ξ else 1 := by
  classical
  unfold futureRemaining
  apply Finset.prod_congr rfl
  intro i _hi
  by_cases h : s < n i
  · have hcast : ((n i : ℤ) - (s : ℤ)) = ((n i - s : ℕ) : ℤ) := by omega
    simp only [h, ↓reduceIte, true_and]
    unfold labelRemaining
    apply Finset.prod_congr rfl
    intro j _hj
    by_cases hj : ξ j = some i <;> simp only [hj, ↓reduceIte]
    rw [hcast]
  · simp [h, labelRemaining]

lemma reducedFuture_eq_prod_label {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) :
    reducedFuture b n z s ξ =
      ∏ i, if s < n i then labelReduced b (n i - s - 1) (z i) i ξ else 1 := by
  classical
  unfold reducedFuture
  apply Finset.prod_congr rfl
  intro i _hi
  by_cases h : s < n i
  · have hcast : ((n i : ℤ) - (s : ℤ) - 1) = ((n i - s - 1 : ℕ) : ℤ) := by omega
    simp only [h, ↓reduceIte, true_and]
    unfold labelReduced
    apply Finset.prod_congr rfl
    intro j _hj
    by_cases hj : ξ j = some i <;> simp only [hj, ↓reduceIte]
    rw [hcast]
  · simp [h, labelReduced]

lemma pastObservationProduct_recordCounts {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (counts : ι → Fin (m + 2)) (ξ : Window (m + 1) ι) :
    pastObservationProduct n z (s + 1) (recordCounts n s counts ξ) =
      pastObservationProduct n z s counts * dueObservationProduct n z s ξ := by
  classical
  unfold pastObservationProduct dueObservationProduct recordCounts
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _hi
  rcases lt_trichotomy (n i) s with h | h | h
  · have hs : n i < s + 1 := by omega
    have hne : n i ≠ s := by omega
    simp [h, hs, hne]
  · subst s
    simp
  · have hs : ¬n i < s + 1 := by omega
    have hn : ¬n i < s := by omega
    have hne : n i ≠ s := by omega
    simp [hn, hs, hne]

lemma independentRemaining_eq_due_mul_future {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) :
    independentRemaining b n z s ξ =
      dueObservationProduct n z s ξ * futureRemaining b n z s ξ := by
  classical
  rw [independentRemaining_eq_prod_label, futureRemaining_eq_prod_label]
  unfold dueObservationProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _hi
  rcases lt_trichotomy (n i) s with h | h | h
  · have hle : ¬s ≤ n i := by omega
    have hlt : ¬s < n i := by omega
    have hne : n i ≠ s := by omega
    simp [hle, hlt, hne]
  · subst s
    simp only [le_refl, ↓reduceIte, lt_self_iff_false, Nat.sub_self]
    simpa using (labelRemaining_time_zero b (z i) i ξ)
  · have hle : s ≤ n i := h.le
    have hne : n i ≠ s := by omega
    simp [hle, h, hne]

lemma futureRemaining_succ {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ℝ} (hb : 0 ≤ b) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) (s : ℕ)
    (ξ : Window (m + 1) ι) :
    futureRemaining b n z s ξ =
      reducedFuture b n z s ξ * birthInverseProduct b n z s ξ := by
  classical
  rw [futureRemaining_eq_prod_label, reducedFuture_eq_prod_label]
  unfold birthInverseProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _hi
  by_cases h : s < n i
  · have hidx : n i - s = (n i - s - 1) + 1 := by omega
    simp only [h, ↓reduceIte]
    rw [hidx, labelRemaining_succ hb (n i - s - 1) (hz₀ i) (hz₁ i)]
    apply mul_eq_mul_left_iff.mpr
    left
    apply Finset.prod_congr rfl
    intro j _hj
    by_cases hj : ξ j = some i <;> simp [entryWeight, h, hj]
  · simp [entryWeight, h]

lemma independentRemaining_advance {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) (c : Option (Fin (m + 1))) :
    independentRemaining b n z (s + 1) (advance ξ c) =
      reducedFuture b n z s ξ * newbornProduct b n z s ξ c := by
  classical
  rw [independentRemaining_eq_prod_label, reducedFuture_eq_prod_label]
  unfold newbornProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _hi
  by_cases h : s < n i
  · have hle : s + 1 ≤ n i := h
    have hidx : n i - (s + 1) = n i - s - 1 := by omega
    have hcast : ((n i : ℤ) - (s : ℤ) - 1) = ((n i - s - 1 : ℕ) : ℤ) := by omega
    simp only [h, hle, hidx, ↓reduceIte, true_and, hcast]
    exact labelRemaining_advance b (n i - s - 1) (z i) i ξ c
  · have hle : ¬s + 1 ≤ n i := by omega
    simp [h, hle]

lemma entryWeight_nonneg {m : ℕ} {ι : Type*} [DecidableEq ι] {b : ℝ}
    (hb : 0 ≤ b) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (s : ℕ) (i : ι) (j : Fin (m + 1)) (ξ : Window (m + 1) ι) :
    0 ≤ entryWeight b n z s i j ξ := by
  classical
  by_cases h : s < n i ∧ ξ j = some i
  · simp [entryWeight, h, newbornWeight_nonneg hb _ (hz₀ i) (hz₁ i)]
  · simp [entryWeight, h]

lemma observationActivity_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ℝ} (hb : 0 ≤ b) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) (s : ℕ)
    (ξ : Window (m + 1) ι) :
    0 ≤ observationActivity b n z s ξ := by
  classical
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => entryWeight_nonneg hb n hz₀ hz₁ s i j ξ))

lemma reducedFuture_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ℝ} (hb : 0 ≤ b) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) (s : ℕ)
    (ξ : Window (m + 1) ι) : 0 ≤ reducedFuture b n z s ξ := by
  classical
  rw [reducedFuture_eq_prod_label]
  apply Finset.prod_nonneg
  intro i _hi
  by_cases h : s < n i
  · simp [h, labelReduced_nonneg hb _ (hz₀ i) (hz₁ i)]
  · simp [h]

lemma reducedFuture_le_one {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ℝ} (hb : 0 ≤ b) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) (s : ℕ)
    (ξ : Window (m + 1) ι) : reducedFuture b n z s ξ ≤ 1 := by
  classical
  rw [reducedFuture_eq_prod_label]
  apply Finset.prod_le_one
  · intro i _hi
    by_cases h : s < n i
    · simp [h, labelReduced_nonneg hb _ (hz₀ i) (hz₁ i)]
    · simp [h]
  · intro i _hi
    by_cases h : s < n i
    · simp [h, labelReduced_le_one hb _ (hz₀ i) (hz₁ i)]
    · simp [h]

end Berw

namespace Berw

lemma newbornProduct_eq_one_sub_sum {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) (c : Option (Fin (m + 1))) :
    newbornProduct b n z s ξ c =
      1 - ∑ i, if s < n i then
        (1 - Phi b (m + 1) (n i - s - 1) (m + 1) (z i)) *
          (copiedFamily ξ i c : ℝ) else 0 := by
  classical
  cases h : copiedLabel ξ c with
  | none => simp [newbornProduct, copiedFamily, h]
  | some a =>
    simp [newbornProduct, copiedFamily, h]
    rw [Finset.prod_eq_single a]
    · rw [Finset.sum_eq_single a]
      · by_cases ha : s < n a <;> simp [ha]
      · intro b _hb hba
        have hab : a ≠ b := Ne.symm hba
        simp [hab]
      · simp
    · intro b _hb hba
      have hab : a ≠ b := Ne.symm hba
      simp [hab]
    · simp

end Berw

namespace Berw

open MeasureTheory Set
open scoped BigOperators

local instance optionFinMeasurableSpaceMultiIntegral (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

lemma observationActivity_eq_label_sum {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (ξ : Window (m + 1) ι) :
    observationActivity b n z s ξ =
      ∑ i, (familyCount ξ i : ℝ) *
        (if s < n i then newbornWeight (m := m) b (n i - s - 1) (z i) else 0) := by
  classical
  unfold observationActivity entryWeight
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases h : s < n i
  · simp only [h, true_and, ↓reduceIte]
    simp only [familyCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  · simp [h]

lemma integral_newbornProduct {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ξ : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ) :
    (∫ c, newbornProduct (b : ℝ) n z s ξ c ∂(choice ξ b hb).toMeasure) =
      1 - observationActivity (b : ℝ) n z s ξ := by
  classical
  have hpoint (c : Option (Fin (m + 1))) := newbornProduct_eq_one_sub_sum
    (b : ℝ) n z s ξ c
  calc
    (∫ c, newbornProduct (b : ℝ) n z s ξ c ∂(choice ξ b hb).toMeasure) =
        ∫ c, (1 - ∑ i, if s < n i then
          (1 - Phi (b : ℝ) (m + 1) (n i - s - 1) (m + 1) (z i)) *
            (copiedFamily ξ i c : ℝ) else 0) ∂(choice ξ b hb).toMeasure := by
      exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = 1 - ∫ c, (∑ i, if s < n i then
          (1 - Phi (b : ℝ) (m + 1) (n i - s - 1) (m + 1) (z i)) *
            (copiedFamily ξ i c : ℝ) else 0) ∂(choice ξ b hb).toMeasure := by
      rw [integral_sub (integrable_const _) .of_finite]
      simp
    _ = 1 - ∑ i, ∫ c, (if s < n i then
          (1 - Phi (b : ℝ) (m + 1) (n i - s - 1) (m + 1) (z i)) *
            (copiedFamily ξ i c : ℝ) else 0) ∂(choice ξ b hb).toMeasure := by
      rw [integral_finset_sum _ (fun _ _ => .of_finite)]
    _ = 1 - ∑ i, if s < n i then
          (1 - Phi (b : ℝ) (m + 1) (n i - s - 1) (m + 1) (z i)) *
            ((familyCount ξ i : ℝ) * (b : ℝ)) else 0 := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases h : s < n i
      · simp only [h, ↓reduceIte, integral_const_mul, integral_copiedFamily]
      · simp [h]
    _ = 1 - observationActivity (b : ℝ) n z s ξ := by
      rw [observationActivity_eq_label_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases h : s < n i
      · simp only [h, ↓reduceIte]
        have hcast : ((n i : ℤ) - (s : ℤ) - 1) = ((n i - s - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        unfold newbornWeight
        ring
      · simp [h]

end Berw

namespace Berw

open MeasureTheory Set
open scoped BigOperators

local instance optionFinMeasurableSpaceMultiStep (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance windowMeasurableSpaceMultiStep (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

/-- The bounded factor `Q_s` in the manuscript: recorded observations and
reduced parent products. -/
noncomputable def observationPrefix {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (counts : ι → Fin (m + 2)) (ξ : Window (m + 1) ι) : ℝ :=
  pastObservationProduct n z s counts * dueObservationProduct n z s ξ *
    reducedFuture b n z s ξ

lemma observationPrefix_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ℝ} (hb : 0 ≤ b) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (s : ℕ) (counts : ι → Fin (m + 2)) (ξ : Window (m + 1) ι) :
    0 ≤ observationPrefix b n z s counts ξ := by
  exact mul_nonneg
    (mul_nonneg (pastObservationProduct_nonneg n hz₀ s counts)
      (dueObservationProduct_nonneg n hz₀ s ξ))
    (reducedFuture_nonneg hb n hz₀ hz₁ s ξ)

lemma observationPrefix_le_one {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ℝ} (hb : 0 ≤ b) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1)
    (s : ℕ) (counts : ι → Fin (m + 2)) (ξ : Window (m + 1) ι) :
    observationPrefix b n z s counts ξ ≤ 1 := by
  apply mul_le_one₀
  · apply mul_le_one₀
    · exact pastObservationProduct_le_one n hz₀ hz₁ s counts
    · exact dueObservationProduct_nonneg n hz₀ s ξ
    · exact dueObservationProduct_le_one n hz₀ hz₁ s ξ
  · exact reducedFuture_nonneg hb n hz₀ hz₁ s ξ
  · exact reducedFuture_le_one hb n hz₀ hz₁ s ξ

lemma observationFunctional_eq_prefix_mul_inv {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ℝ} (hb : 0 ≤ b) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) (s : ℕ)
    (st : ObservationState m ι) :
    observationFunctional b n z s st =
      observationPrefix b n z s st.2 st.1 * birthInverseProduct b n z s st.1 := by
  unfold observationFunctional observationPrefix
  rw [independentRemaining_eq_due_mul_future,
    futureRemaining_succ hb n hz₀ hz₁]
  ring

lemma observationFunctional_after_advance {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ)
    (counts : ι → Fin (m + 2)) (ξ : Window (m + 1) ι) (c : Option (Fin (m + 1))) :
    observationFunctional b n z (s + 1)
        (advance ξ c, recordCounts n s counts ξ) =
      observationPrefix b n z s counts ξ * newbornProduct b n z s ξ c := by
  unfold observationFunctional observationPrefix
  rw [pastObservationProduct_recordCounts, independentRemaining_advance]
  ring

lemma integral_observationFunctional_step {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ξ : Window (m + 1) ι) (counts : ι → Fin (m + 2)) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) (s : ℕ) :
    (∫ ξ', observationFunctional (b : ℝ) n z (s + 1)
        (ξ', recordCounts n s counts ξ) ∂(step ξ b hb).toMeasure) =
      observationPrefix (b : ℝ) n z s counts ξ *
        (1 - observationActivity (b : ℝ) n z s ξ) := by
  classical
  rw [integral_step]
  simp_rw [observationFunctional_after_advance]
  rw [integral_const_mul, integral_newbornProduct]

lemma observationFunctional_conditional_bounds {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ξ : Window (m + 1) ι) (counts : ι → Fin (m + 2)) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) (s : ℕ) :
    0 ≤ observationFunctional (b : ℝ) n z s (ξ, counts) -
        (∫ ξ', observationFunctional (b : ℝ) n z (s + 1)
          (ξ', recordCounts n s counts ξ) ∂(step ξ b hb).toMeasure) ∧
      observationFunctional (b : ℝ) n z s (ξ, counts) -
        (∫ ξ', observationFunctional (b : ℝ) n z (s + 1)
          (ξ', recordCounts n s counts ξ) ∂(step ξ b hb).toMeasure) ≤
          observationActivity (b : ℝ) n z s ξ ^ 2 := by
  classical
  have hu : ∀ x ∈ (Finset.univ : Finset (ι × Fin (m + 1))),
      0 ≤ entryWeight (b : ℝ) n z s x.1 x.2 ξ := by
    intro x _hx
    exact entryWeight_nonneg b.property n hz₀ hz₁ s x.1 x.2 ξ
  have hp := comparison_product_bounds (Finset.univ : Finset (ι × Fin (m + 1)))
    (fun x => entryWeight (b : ℝ) n z s x.1 x.2 ξ) hu
  simp only [Fintype.prod_prod_type, Fintype.sum_prod_type] at hp
  have hQ0 := observationPrefix_nonneg b.property n hz₀ hz₁ s counts ξ
  have hQ1 := observationPrefix_le_one b.property n hz₀ hz₁ s counts ξ
  have hU0 := observationActivity_nonneg b.property n hz₀ hz₁ s ξ
  have hcur : observationFunctional (b : ℝ) n z s (ξ, counts) =
      observationPrefix (b : ℝ) n z s counts ξ *
        birthInverseProduct (b : ℝ) n z s ξ := by
    exact observationFunctional_eq_prefix_mul_inv b.property n hz₀ hz₁ s (ξ, counts)
  rw [hcur]
  rw [integral_observationFunctional_step ξ counts b hb n hz₀ hz₁]
  have hlo := mul_le_mul_of_nonneg_left hp.1 hQ0
  have hhi := mul_le_mul_of_nonneg_left hp.2 hQ0
  have hdrop : observationPrefix (b : ℝ) n z s counts ξ *
      observationActivity (b : ℝ) n z s ξ ^ 2 ≤
        observationActivity (b : ℝ) n z s ξ ^ 2 := by
    calc
      observationPrefix (b : ℝ) n z s counts ξ *
          observationActivity (b : ℝ) n z s ξ ^ 2 ≤
        1 * observationActivity (b : ℝ) n z s ξ ^ 2 :=
          mul_le_mul_of_nonneg_right hQ1
            (sq_nonneg (observationActivity (b : ℝ) n z s ξ))
      _ = observationActivity (b : ℝ) n z s ξ ^ 2 := one_mul _
  change 0 ≤ observationPrefix (b : ℝ) n z s counts ξ *
      birthInverseProduct (b : ℝ) n z s ξ -
      observationPrefix (b : ℝ) n z s counts ξ *
        (1 - observationActivity (b : ℝ) n z s ξ) ∧ _
  unfold birthInverseProduct observationActivity at *
  constructor
  · exact sub_nonneg.mpr hlo
  · apply le_trans ?_ hdrop
    calc
      observationPrefix (b : ℝ) n z s counts ξ *
          (∏ i, ∏ j, (1 + entryWeight (b : ℝ) n z s i j ξ)⁻¹) -
          observationPrefix (b : ℝ) n z s counts ξ *
            (1 - ∑ i, ∑ j, entryWeight (b : ℝ) n z s i j ξ) ≤
        observationPrefix (b : ℝ) n z s counts ξ *
          (1 - ∑ i, ∑ j, entryWeight (b : ℝ) n z s i j ξ +
            (∑ i, ∑ j, entryWeight (b : ℝ) n z s i j ξ) ^ 2) -
          observationPrefix (b : ℝ) n z s counts ξ *
            (1 - ∑ i, ∑ j, entryWeight (b : ℝ) n z s i j ξ) :=
        sub_le_sub_right hhi _
      _ = observationPrefix (b : ℝ) n z s counts ξ *
          (∑ i, ∑ j, entryWeight (b : ℝ) n z s i j ξ) ^ 2 := by ring

end Berw

namespace Berw

open MeasureTheory Set
open scoped BigOperators

local instance optionFinMeasurableSpaceMultiTrajectory (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance windowMeasurableSpaceMultiTrajectory (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

local instance observationStateMeasurableSpaceMultiTrajectory (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window (m + 1) ι × (ι → Fin (m + 2))) := ⊤

lemma integral_observationStep {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) (s : ℕ) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (st : ObservationState m ι)
    (f : ObservationState m ι → ℝ) :
    (∫ st', f st' ∂(observationStep n s b hb st).toMeasure) =
      ∫ ξ', f (ξ', recordCounts n s st.2 st.1) ∂(step st.1 b hb).toMeasure := by
  classical
  unfold observationStep
  rw [← PMF.toMeasure_map _ _ (measurable_of_finite _)]
  exact integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable

lemma observationTrajectoryProduct_step_bounds {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) (s : ℕ) :
    0 ≤ (∫ st, observationFunctional (b : ℝ) n z s st
          ∂(observationTrajectory η b hb n s).toMeasure) -
        ∫ st, observationFunctional (b : ℝ) n z (s + 1) st
          ∂(observationTrajectory η b hb n (s + 1)).toMeasure ∧
      (∫ st, observationFunctional (b : ℝ) n z s st
          ∂(observationTrajectory η b hb n s).toMeasure) -
        ∫ st, observationFunctional (b : ℝ) n z (s + 1) st
          ∂(observationTrajectory η b hb n (s + 1)).toMeasure ≤
        ∫ st, observationActivity (b : ℝ) n z s st.1 ^ 2
          ∂(observationTrajectory η b hb n s).toMeasure := by
  classical
  let μ := (observationTrajectory η b hb n s).toMeasure
  let Fcur : ObservationState m ι → ℝ := observationFunctional (b : ℝ) n z s
  let Cnext : ObservationState m ι → ℝ := fun st =>
    ∫ ξ', observationFunctional (b : ℝ) n z (s + 1)
      (ξ', recordCounts n s st.2 st.1) ∂(step st.1 b hb).toMeasure
  let U : ObservationState m ι → ℝ := fun st => observationActivity (b : ℝ) n z s st.1
  have hpoint (st : ObservationState m ι) :
      0 ≤ Fcur st - Cnext st ∧ Fcur st - Cnext st ≤ U st ^ 2 := by
    exact observationFunctional_conditional_bounds st.1 st.2 b hb n hz₀ hz₁ s
  have hnext :
      (∫ st, observationFunctional (b : ℝ) n z (s + 1) st
        ∂(observationTrajectory η b hb n (s + 1)).toMeasure) =
        ∫ st, Cnext st ∂μ := by
    rw [observationTrajectory_succ, PMF.integral_bind_fintype]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun st => integral_observationStep n s b hb st _)
  have hlo : 0 ≤ ∫ st, (Fcur st - Cnext st) ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall (fun st => (hpoint st).1))
  have hhi : (∫ st, (Fcur st - Cnext st) ∂μ) ≤ ∫ st, U st ^ 2 ∂μ :=
    integral_mono_ae .of_finite .of_finite
      (Filter.Eventually.of_forall (fun st => (hpoint st).2))
  rw [integral_sub .of_finite .of_finite] at hlo hhi
  change 0 ≤ (∫ st, Fcur st ∂μ) -
      (∫ st, observationFunctional (b : ℝ) n z (s + 1) st
        ∂(observationTrajectory η b hb n (s + 1)).toMeasure) ∧
    (∫ st, Fcur st ∂μ) -
      (∫ st, observationFunctional (b : ℝ) n z (s + 1) st
        ∂(observationTrajectory η b hb n (s + 1)).toMeasure) ≤ ∫ st, U st ^ 2 ∂μ
  rw [hnext]
  exact ⟨hlo, hhi⟩

/-- The product actually recorded on an observation-augmented history at a
horizon dominating all deadlines. -/
noncomputable def observedProduct {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) (z : ι → ℝ) (H : ℕ)
    (st : ObservationState m ι) : ℝ :=
  pastObservationProduct n z H st.2 * dueObservationProduct n z H st.1

lemma futureRemaining_eq_one_of_forall_le {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (H : ℕ)
    (hH : ∀ i, n i ≤ H) (ξ : Window (m + 1) ι) :
    futureRemaining b n z H ξ = 1 := by
  classical
  rw [futureRemaining_eq_prod_label]
  apply Finset.prod_eq_one
  intro i _hi
  have h : ¬H < n i := Nat.not_lt.mpr (hH i)
  simp [h]

lemma observationFunctional_at_horizon {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ℝ) (n : ι → ℕ) (z : ι → ℝ) (H : ℕ)
    (hH : ∀ i, n i ≤ H) (st : ObservationState m ι) :
    observationFunctional b n z H st = observedProduct n z H st := by
  unfold observationFunctional observedProduct
  rw [independentRemaining_eq_due_mul_future,
    futureRemaining_eq_one_of_forall_le b n z H hH, mul_one]

/-- Full distinct-time Lemma 3.2 comparison on the actual BERW transition.
The initial term is the product of the independent-family `Phi` factors over
all labelled physical entries.  At `H`, the second term is the joint product
of observations recorded at their individual deadlines. -/
lemma observationTrajectory_pgf_comparison {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) (H : ℕ)
    (hH : ∀ i, n i ≤ H) :
    0 ≤ independentRemaining (b : ℝ) n z 0 η -
        (∫ st, observedProduct n z H st
          ∂(observationTrajectory η b hb n H).toMeasure) ∧
      independentRemaining (b : ℝ) n z 0 η -
        (∫ st, observedProduct n z H st
          ∂(observationTrajectory η b hb n H).toMeasure) ≤
        ∑ s ∈ Finset.range H, ∫ st, observationActivity (b : ℝ) n z s st.1 ^ 2
          ∂(observationTrajectory η b hb n s).toMeasure := by
  classical
  let F : ℕ → ℝ := fun s => ∫ st, observationFunctional (b : ℝ) n z s st
    ∂(observationTrajectory η b hb n s).toMeasure
  let E : ℕ → ℝ := fun s => ∫ st, observationActivity (b : ℝ) n z s st.1 ^ 2
    ∂(observationTrajectory η b hb n s).toMeasure
  have hstep : ∀ s < H, 0 ≤ F s - F (s + 1) ∧ F s - F (s + 1) ≤ E s := by
    intro s _hs
    exact observationTrajectoryProduct_step_bounds η b hb n hz₀ hz₁ s
  have h := telescoping_step_bounds F E H hstep
  have hzero : F 0 = independentRemaining (b : ℝ) n z 0 η := by
    simp [F, observationTrajectory_zero, PMF.toMeasure_pure, integral_dirac,
      observationFunctional, pastObservationProduct]
  have hlast : F H = ∫ st, observedProduct n z H st
      ∂(observationTrajectory η b hb n H).toMeasure := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun st =>
      observationFunctional_at_horizon (b : ℝ) n z H hH st)
  rw [← hzero, ← hlast]
  exact h

end Berw

namespace Berw

open MeasureTheory Set
open scoped BigOperators

local instance optionFinMeasurableSpaceMultiMarginal (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance windowMeasurableSpaceMultiMarginal (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window m ι) := ⊤

local instance observationStateMeasurableSpaceMultiMarginal (m : ℕ) (ι : Type*) :
    MeasurableSpace (Window (m + 1) ι × (ι → Fin (m + 2))) := ⊤

lemma observationStep_map_fst {m : ℕ} {ι : Type*} [DecidableEq ι]
    (n : ι → ℕ) (s : ℕ) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (st : ObservationState m ι) :
    (observationStep n s b hb st).map Prod.fst = step st.1 b hb := by
  classical
  simp [observationStep, PMF.map_comp, Function.comp_def]
  change PMF.map id (step st.1 b hb) = step st.1 b hb
  exact PMF.map_id _

/-- Adding recorded observations does not change the underlying physical
BERW trajectory. -/
lemma observationTrajectory_map_fst {m : ℕ} {ι : Type*} [DecidableEq ι]
    (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) (s : ℕ) :
    (observationTrajectory η b hb n s).map Prod.fst = trajectory η b hb s := by
  induction s with
  | zero => simp [observationTrajectory, trajectory, PMF.map]
  | succ s ih =>
      rw [observationTrajectory_succ, trajectory_succ, PMF.map_bind]
      simp only [observationStep_map_fst]
      change (observationTrajectory η b hb n s).bind
        ((fun ξ => step ξ b hb) ∘ Prod.fst) = _
      rw [← PMF.bind_map (observationTrajectory η b hb n s) Prod.fst
        (fun ξ => step ξ b hb), ih]

lemma integral_observationActivity_sq_original {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) (z : ι → ℝ) (s : ℕ) :
    (∫ st, observationActivity (b : ℝ) n z s st.1 ^ 2
        ∂(observationTrajectory η b hb n s).toMeasure) =
      ∫ ξ, observationActivity (b : ℝ) n z s ξ ^ 2
        ∂(trajectory η b hb s).toMeasure := by
  classical
  calc
    (∫ st, observationActivity (b : ℝ) n z s st.1 ^ 2
        ∂(observationTrajectory η b hb n s).toMeasure) =
        ∫ ξ, observationActivity (b : ℝ) n z s ξ ^ 2
          ∂((observationTrajectory η b hb n s).map Prod.fst).toMeasure := by
      rw [← PMF.toMeasure_map (Prod.fst : ObservationState m ι → Window (m + 1) ι)
        (observationTrajectory η b hb n s) (measurable_of_finite _)]
      exact (integral_map
        (μ := (observationTrajectory η b hb n s).toMeasure)
        (φ := (Prod.fst : ObservationState m ι → Window (m + 1) ι))
        (f := fun ξ => observationActivity (b : ℝ) n z s ξ ^ 2)
        (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable).symm
    _ = ∫ ξ, observationActivity (b : ℝ) n z s ξ ^ 2
        ∂(trajectory η b hb s).toMeasure := by
      rw [observationTrajectory_map_fst]

/-- Distinct-time R5 with every expectation written against the original
finite BERW trajectory. -/
lemma trajectory_multivariate_pgf_comparison {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Window (m + 1) ι) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) (n : ι → ℕ) {z : ι → ℝ}
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) (H : ℕ)
    (hH : ∀ i, n i ≤ H) :
    0 ≤ independentRemaining (b : ℝ) n z 0 η -
        (∫ st, observedProduct n z H st
          ∂(observationTrajectory η b hb n H).toMeasure) ∧
      independentRemaining (b : ℝ) n z 0 η -
        (∫ st, observedProduct n z H st
          ∂(observationTrajectory η b hb n H).toMeasure) ≤
        ∑ s ∈ Finset.range H, ∫ ξ, observationActivity (b : ℝ) n z s ξ ^ 2
          ∂(trajectory η b hb s).toMeasure := by
  classical
  rcases observationTrajectory_pgf_comparison η b hb n hz₀ hz₁ H hH with ⟨h0, h1⟩
  refine ⟨h0, h1.trans_eq ?_⟩
  apply Finset.sum_congr rfl
  intro s _hs
  exact integral_observationActivity_sq_original η b hb n z s

end Berw
