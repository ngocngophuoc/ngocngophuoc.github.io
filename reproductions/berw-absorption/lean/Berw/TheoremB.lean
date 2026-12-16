import Berw.R10Dependent
import Berw.RandomWindow
import Berw.TheoremCLaplace

namespace Berw

open Filter MeasureTheory ProbabilityTheory Set
open Berw.R10
open scoped BigOperators ENNReal Topology unitInterval

local instance theoremBOptionFinMeasurableSpace (m : ℕ) :
    MeasurableSpace (Option (Fin m)) := ⊤

local instance theoremBWindowMeasurableSpace (m : ℕ) :
    MeasurableSpace (Window m (Fin m)) := ⊤

set_option autoImplicit false

/-- An argument assigned to an inherited family label, seen as a
natural-position argument for R10.  The proposition searches only for the same
label, not for its current physical location.  For `j` coming from a concrete
`i : Fin m` this is definitionally supported. -/
noncomputable def thinningNatArg {m : ℕ} (b : Fin m → Bool) (z : ℝ) (j : ℕ) : ℝ :=
  if ∃ i : Fin m, i.val + 1 = j ∧ b i then z else 0

lemma thinningNatArg_self {m : ℕ} (b : Fin m → Bool) (z : ℝ) (i : Fin m) :
    thinningNatArg b z (i.val + 1) = if b i then z else 0 := by
  classical
  by_cases hb : b i
  · rw [thinningNatArg, if_pos ⟨i, rfl, hb⟩]
    simp [hb]
  · rw [thinningNatArg, if_neg]
    · simp [hb]
    · rintro ⟨j, hj, hbj⟩
      apply hb
      have hji : j = i := Fin.ext (by omega)
      simpa [hji] using hbj

lemma selectedArgument_thinningNatArg {m : ℕ} (J : Finset ℕ)
    (b : Fin m → Bool) (z : ℝ) (i : Fin m) :
    selectedArgument J (thinningNatArg b z) i =
      if i.val + 1 ∈ J ∧ b i then z else (if i.val + 1 ∈ J then 0 else 1) := by
  classical
  by_cases hmem : i.val + 1 ∈ J
  · by_cases hb : b i
    · have hex : ∃ k : Fin m, k.val + 1 = i.val + 1 ∧ b k := ⟨i, rfl, hb⟩
      simp only [selectedArgument, hmem, hb, and_true, ↓reduceIte]
      unfold thinningNatArg
      rw [if_pos hex]
    · have hni : ¬∃ k : Fin m, k.val + 1 = i.val + 1 ∧ b k := by
        intro h
        obtain ⟨k, hk, hkb⟩ := h
        have hki : k = i := by
          apply Fin.ext
          omega
        exact hb (hki.symm ▸ hkb)
      simp only [selectedArgument, hmem, hb, and_false, ↓reduceIte]
      unfold thinningNatArg
      rw [if_neg hni]
      simp
  · simp [selectedArgument, hmem]

/-- Fubini's two orders for a bounded product-measure integral. -/
lemma integral_thinning_swap {Ω Δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Δ]
    (μ : Measure Ω) (ν : Measure Δ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : Ω × Δ → ℝ) (C : ℝ) (hF : ∀ z, F z ∈ Set.Icc (-C) C)
    (hFmeas : Measurable F) :
    Integrable F (μ.prod ν) ∧
      (∫ z, F z ∂(μ.prod ν) = ∫ b, ∫ ξ, F (ξ, b) ∂μ ∂ν) ∧
      (∫ z, F z ∂(μ.prod ν) = ∫ ξ, ∫ b, F (ξ, b) ∂ν ∂μ) := by
  have hfi : Integrable F (μ.prod ν) := by
    apply MemLp.integrable (q := 1) le_rfl
    apply MemLp.of_bound hFmeas.aestronglyMeasurable C
    filter_upwards with z
    exact abs_le.mpr (Set.mem_Icc.mp (hF z))
  exact ⟨hfi, by simpa using (MeasureTheory.integral_prod_symm F hfi),
    by simpa using (MeasureTheory.integral_prod F hfi)⟩

lemma thinningProduct_mem_Icc {m : ℕ} (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (b : Fin m → Bool) (A : Fin m → ℕ) :
    (∏ i, (if b i then z else 0) ^ A i) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hfactor (i : Fin m) : (if b i then z else 0) ^ A i ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hb : b i
    · simp only [hb, ↓reduceIte]
      exact ⟨pow_nonneg hz0 _, pow_le_one₀ hz0 hz1⟩
    · cases hA : A i <;> simp [hb, hA]
  exact ⟨Finset.prod_nonneg (fun i _ => (hfactor i).1),
    Finset.prod_le_one (fun i _ => (hfactor i).1) (fun i _ => (hfactor i).2)⟩

lemma integrable_bounded_countable {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : Ω → ℝ} {C : ℝ}
    (hF : ∀ ω, ‖F ω‖ ≤ C) : Integrable F μ := by
  apply MemLp.integrable (q := 1) le_rfl
  exact MemLp.of_bound (measurable_of_countable F).aestronglyMeasurable C
    (Filter.Eventually.of_forall hF)

/-- At total probability, an integral of a function taking values in `[0,1]`
again lies in `[0,1]`. -/
lemma integral_mem_Icc_zero_one_probability {Ω : Type*} [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ}
    (hF : ∀ ω, F ω ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, F ω ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hfi : Integrable F μ := by
    apply integrable_bounded_countable μ (C := 1)
    intro ω
    have h := hF ω
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  refine ⟨integral_nonneg_of_ae (Filter.Eventually.of_forall (fun ω => (hF ω).1)), ?_⟩
  calc
    (∫ ω, F ω ∂μ) ≤ ∫ _ω, (1 : ℝ) ∂μ :=
      integral_mono hfi (integrable_const 1) (fun ω => (hF ω).2)
    _ = 1 := by simp

/-- The R10 selected-argument/window product is the actual common-time
product used in Theorem B.  An initially absent label cannot reappear, so the
arbitrary deadline attached to it is immaterial. -/
lemma thinning_integrand_eq_of_isBERWPath {m : ℕ} (p lam a x z : ℝ)
    (J : Finset ℕ) (b : Fin (m + 1) → Bool)
    (ξ : ℕ → Window (m + 1) (Fin (m + 1)))
    (hstart : ξ 0 = R10.selectedInitialWindow (m := m + 1) J)
    (hpath : IsBERWPath ξ) :
    (∏ i, R10.selectedArgument J (thinningNatArg b z) i ^
        familyCount (ξ (R10.observationTime lam (m + 1) a
          (R10.selectedHeight J (fun _ => x) i))) i) =
      ∏ i, (if b i then z else 0) ^ familyCount (ξ (R10.observationTime lam (m + 1) a x)) i := by
  classical
  let F : Fin (m + 1) → ℝ := fun i => R10.selectedArgument J (thinningNatArg b z) i ^
    familyCount (ξ (R10.observationTime lam (m + 1) a
      (R10.selectedHeight J (fun _ => x) i))) i
  let G : Fin (m + 1) → ℝ := fun i => (if b i then z else 0) ^
    familyCount (ξ (R10.observationTime lam (m + 1) a x)) i
  change (∏ i, F i) = (∏ i, G i)
  refine Finset.prod_congr rfl (fun i hi => ?_)
  dsimp only [F, G]
  by_cases hmem : i.val + 1 ∈ J
  · simp only [selectedArgument_thinningNatArg, hmem, true_and, ↓reduceIte,
      R10.selectedHeight, reduceCtorEq]
  · have hzero : familyCount (R10.selectedInitialWindow J) i = 0 := by
      rw [R10.selectedInitialWindow, familyCount_initialWindow]
      simp [hmem]
    rw [← hstart] at hzero
    have hfuture : ∀ n : ℕ, familyCount (ξ n) i = 0 := by
      intro n
      exact familyCount_eq_zero_of_le hpath i hzero (Nat.zero_le n)
    simp only [selectedArgument_thinningNatArg, hmem, and_false, ↓reduceIte,
      R10.selectedHeight]
    by_cases hb : b i <;> simp [hb, hfuture]

noncomputable def theoremBTaylorCoeff (p lam R M : ℝ) : ℝ :=
  (kappa p lam) ^ 2 * M * Real.exp (2 * R) / 2

noncomputable def theoremBTotalDecayCoeff (p lam R M : ℝ) : ℝ :=
  R10.jointProductDecayCoeff p lam R M + theoremBTaylorCoeff p lam R M

lemma ae_theoremB_start {m : ℕ} (J : Finset ℕ) (b : NNReal)
    (hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1) :
    ∀ᵐ ξ ∂berwPathMeasure (R10.selectedInitialWindow (m := m + 1) J) b hb,
      ξ 0 = R10.selectedInitialWindow (m := m + 1) J := by
  have hmap := congrArg
    (fun μ : Measure (Window (m + 1) (Fin (m + 1))) =>
      μ {w | w ≠ R10.selectedInitialWindow (m := m + 1) J})
    (berwPathMeasure_zero (R10.selectedInitialWindow (m := m + 1) J) b hb)
  rw [Measure.map_apply (by fun_prop)
    (Set.toFinite _).measurableSet, Measure.dirac_apply] at hmap
  rw [ae_iff]
  simpa using hmap

/-- Deterministic Theorem B: the exact Poisson-geometric PGF approximation for
an independent common-time thinning of every initial family. -/
theorem exists_deterministic_TheoremB {p R M : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hR : 0 < R) (hM : 0 < M) :
    ∃ lam a0 : ℝ, 0 < lam ∧ p * (Real.exp lam - 1) = lam ∧ 1 < a0 ∧
      0 < R10.observationDecayRate p lam ∧ R10.observationDecayRate p lam ≤ 1 ∧
      ∀ (m : ℕ) (a : ℝ), 1 ≤ m → a0 ≤ a → a ≤ ((m + 1 : ℕ) : ℝ) →
        ∀ (J : Finset ℕ) (x z : ℝ) (y : I), (∀ j ∈ J, 1 ≤ j ∧ j ≤ m + 1) →
          |x| ≤ R → 0 ≤ z → z ≤ 1 →
          (∑ j ∈ J, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤ M * a →
          let pn : NNReal := ⟨p, hp.le⟩
          let b : NNReal := pn / ((m + 1 : ℕ) : NNReal)
          let hb : ((m + 1 : ℕ) : NNReal) * b ≤ 1 := birthParam_mul_le pn hp1.le
          let μ := berwPathMeasure
            (R10.selectedInitialWindow (m := m + 1) J : Window (m + 1) (Fin (m + 1))) b hb
          |(∫ ξ, (y : ℝ) ^ (nonemptyLabels (familyCount
                (ξ (R10.observationTime lam (m + 1) a x)))).card *
              z ^ occupancy (ξ (R10.observationTime lam (m + 1) a x)) ∂μ) -
            Real.exp (-(kappa p lam * Real.exp (-x)) *
              ((∑ j ∈ J, weight p lam ((j : ℝ) / ((m + 1 : ℕ) : ℝ))) / a) *
              (1 - (y : ℝ) * geometricPGF p z))| ≤
            theoremBTotalDecayCoeff p lam R M *
                a ^ (-R10.observationDecayRate p lam) +
              R10.jointProductLogCoeff p lam R M *
                (Real.log a / ((m + 1 : ℕ) : ℝ)) := by
  obtain ⟨lam, a0, hlam, hlamroot, ha0, hcpos, hc1, hR10⟩ :=
    R10.exists_uniform_actual_prod_observationTime_error_equal_sets hp hp1 hR hM
  refine ⟨lam, a0, hlam, hlamroot, ha0, hcpos, hc1, ?_⟩
  intro m a hm ha0a ham J x z y hI hx hz0 hz1 hV
  let N : ℕ := m + 1
  let pn : NNReal := ⟨p, hp.le⟩
  let b : NNReal := pn / (N : NNReal)
  let hb : (N : NNReal) * b ≤ 1 := by
    dsimp [N]
    exact birthParam_mul_le pn hp1.le
  let μ := berwPathMeasure
    (R10.selectedInitialWindow (m := m + 1) J : Window N (Fin N)) b hb
  let ν := labelThinningMeasure (ι := Fin N) y
  let n : ℕ := R10.observationTime lam N a x
  let F : (ℕ → Window N (Fin N)) → (Fin N → Bool) → ℝ := fun ξ bb =>
    ∏ i, (if bb i then z else 0) ^ familyCount (ξ n) i
  let w : Fin N → ℝ := fun i =>
    if i.val + 1 ∈ J then weight p lam (((i.val + 1 : ℕ) : ℝ) / (N : ℝ)) else 0
  let D : (Fin N → Bool) → ℝ := theoremBExponent p (kappa p lam) a x z w
  let E0 : ℝ := R10.jointProductDecayCoeff p lam R M *
      a ^ (-R10.observationDecayRate p lam) +
    R10.jointProductLogCoeff p lam R M * (Real.log a / (N : ℝ))
  let V : ℝ := ∑ j ∈ J, weight p lam ((j : ℝ) / (N : ℝ))
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have ha : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hκ : 0 < kappa p lam := R10.kappa_pos_of_root hp hp1 hlam
  have hpath : ∀ᵐ ξ ∂μ, IsBERWPath ξ := ae_isBERWPath_berwPathMeasure _ _ _
  have hstart : ∀ᵐ ξ ∂μ, ξ 0 = R10.selectedInitialWindow (m := m + 1) J :=
    ae_theoremB_start J b hb
  letI : MeasurableSpace (Option (Fin N)) := ⊤
  letI : MeasurableSpace (Window N (Fin N)) := ⊤
  have hg : geometricPGF p z ∈ Set.Icc (0 : ℝ) 1 := by
    have h := R10.one_sub_geometricPGF_mem_Icc hp hp1 hz0 hz1
    constructor <;> linarith [h.1, h.2]
  have hnat (bb : Fin N → Bool) (j : ℕ) :
      thinningNatArg bb z j ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [thinningNatArg]
    split_ifs <;> simp [hz0, hz1]
  have hw0 (i : Fin N) : 0 ≤ w i := by
    dsimp [w]
    split_ifs with hmem
    · exact (mul_nonneg hp.le (by positivity)).trans
        (mul_pos_le_weight hp.le hlam.le (by positivity))
    · exact le_rfl
  have hw1 (i : Fin N) : w i ≤ 1 := by
    dsimp [w]
    split_ifs with hmem
    · have hj : 1 ≤ i.val + 1 := by omega
      have hjm : i.val + 1 ≤ N := by omega
      apply R10.weight_le_one_of_root hp hlam hlamroot (by positivity)
      apply (div_le_one hN).2
      exact_mod_cast hjm
    · exact zero_le_one
  have hVdef : V = ∑ j ∈ J, weight p lam ((j : ℝ) / (N : ℝ)) := rfl
  have hWsum : (∑ i : Fin N, w i) = V := by
    dsimp [w, V]
    exact R10.sum_fin_positions J hI (fun j =>
      weight p lam ((j : ℝ) / (N : ℝ)))
  have hsumle : (∑ i : Fin N, w i) ≤ M * a := by
    rw [hWsum]
    simpa only [V, N] using hV
  have hmeanD : (∫ bb, D bb ∂ν) = kappa p lam * Real.exp (-x) *
      ((∑ j ∈ J, weight p lam ((j : ℝ) / (N : ℝ))) / a) *
        (1 - (y : ℝ) * geometricPGF p z) := by
    have h := integral_theoremBExponent p (kappa p lam) a x z w y
    rw [hWsum] at h
    exact h
  have hDQ0 : ∀ᵐ bb ∂ν, 0 ≤ D bb := by
    filter_upwards with bb
    have hcoef : 0 ≤ kappa p lam * Real.exp (-x) / a := by positivity
    unfold D theoremBExponent twoChoiceWeight
    apply Finset.sum_nonneg
    intro i hi
    by_cases hb : bb i
    · simp only [hb, ↓reduceIte]
      exact mul_nonneg (mul_nonneg hcoef (hw0 i)) (sub_nonneg.mpr hg.2)
    · simp only [hb, ↓reduceIte]
      exact mul_nonneg hcoef (hw0 i)
  have hDQ2 : MemLp D 2 ν := by
    exact (memLp_two_iff_integrable_sq
      (measurable_of_finite _).aestronglyMeasurable).2 .of_finite
  have hTaylor : |(∫ bb, Real.exp (-D bb) ∂ν) -
      Real.exp (-(∫ bb, D bb ∂ν))| ≤ ProbabilityTheory.variance D ν / 2 :=
    abs_integral_exp_neg_sub_exp_neg_integral_le_variance_div_two ν D
      (measurable_of_finite _).aestronglyMeasurable hDQ2 hDQ0
  have hExpD (bb : Fin N → Bool) :
      Real.exp (-(kappa p lam / a) * ∑ j ∈ J,
        (weight p lam ((j : ℝ) / (N : ℝ)) * Real.exp (-x) *
          (1 - geometricPGF p (thinningNatArg bb z j)))) =
        Real.exp (-D bb) := by
    congr 1
    dsimp [D, theoremBExponent, twoChoiceWeight]
    let A : ℕ → ℝ := fun j =>
      ((weight p lam ((j : ℝ) / (N : ℝ)) * Real.exp (-x) *
        (1 - geometricPGF p (thinningNatArg bb z j))) : ℝ)
    have hsum := R10.sum_fin_positions J hI A
    dsimp only [A] at hsum
    rw [← hsum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hb : bb i <;>
      simp [thinningNatArg_self, hb, geometricPGF, w] <;> split_ifs <;> ring
  have hper (bb : Fin N → Bool) :
      |(∫ ξ, F ξ bb ∂μ) - Real.exp (-D bb)| ≤ E0 := by
    have hR10b := hR10 m a hm ha0a ham J (fun _ => x)
      (thinningNatArg bb z) hI (fun j _ => hx)
      (fun j _ => (hnat bb j).1) (fun j _ => (hnat bb j).2) hV
    have heq : (∫ ξ, F ξ bb ∂μ) =
        (∫ ξ, ∏ i, selectedArgument J (thinningNatArg bb z) i ^
          familyCount (ξ (R10.observationTime lam N a
            (selectedHeight J (fun _ => x) i))) i ∂μ) := by
      apply integral_congr_ae
      filter_upwards [hstart, hpath] with ξ hξstart hξpath
      exact (thinning_integrand_eq_of_isBERWPath p lam a x z J bb ξ
        hξstart hξpath).symm
    dsimp only at hR10b
    rw [heq, ← hExpD bb]
    simpa only [E0, N] using hR10b
  have hnorm : ‖∫ bb, ((∫ ξ, F ξ bb ∂μ) - Real.exp (-D bb)) ∂ν‖ ≤ E0 := by
    calc
      ‖∫ bb, ((∫ ξ, F ξ bb ∂μ) - Real.exp (-D bb)) ∂ν‖ ≤ E0 * ν.real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall (fun bb => hper bb))
      _ = E0 := by simp
  have hFmeas : Measurable (fun q : (ℕ → Window N (Fin N)) × (Fin N → Bool) =>
      F q.1 q.2) := by
    dsimp only [F]
    apply Finset.measurable_prod
    intro i hi
    apply Measurable.pow
    · have hbi : Measurable (fun q : (ℕ → Window N (Fin N)) × (Fin N → Bool) => q.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      exact Measurable.ite ((measurableSet_singleton true).preimage hbi)
        measurable_const measurable_const
    · have hw : Measurable (fun v : Window N (Fin N) => familyCount v i) :=
        measurable_of_countable _
      exact hw.comp ((measurable_pi_apply n).comp measurable_fst)
  have hFubini := integral_thinning_swap μ ν (fun q => F q.1 q.2) 1 (fun q => by
    have h := thinningProduct_mem_Icc z hz0 hz1 q.2
      (fun i => familyCount (q.1 n) i)
    exact ⟨by dsimp only [F]; linarith [h.1], by simpa only [F] using h.2⟩) hFmeas
  have hswap : (∫ bb, (∫ ξ, F ξ bb ∂μ) ∂ν) =
      ∫ ξ, (∫ bb, F ξ bb ∂ν) ∂μ := by
    rw [← hFubini.2.1, hFubini.2.2]
  have hmain : |(∫ ξ, (∫ bb, F ξ bb ∂ν) ∂μ) -
      (∫ bb, Real.exp (-D bb) ∂ν)| ≤ E0 := by
    rw [← hswap, ← integral_sub (.of_finite) (.of_finite)]
    simpa only [Real.norm_eq_abs] using hnorm
  have hthin : (∫ ξ, (∫ bb, F ξ bb ∂ν) ∂μ) =
      ∫ ξ, (y : ℝ) ^ (nonemptyLabels (familyCount (ξ n))).card *
        z ^ occupancy (ξ n) ∂μ := by
    apply integral_congr_ae
    filter_upwards with ξ
    simpa only [F, ν, N] using integral_labelThinning_window_pgf y z (ξ n)
  have hVar : ProbabilityTheory.variance D ν / 2 ≤
      (theoremBTaylorCoeff p lam R M) / a := by
    have hd := variance_theoremBExponent_le_weight_sum
      p (kappa p lam) a x z w y (fun i => ⟨hw0 i, hw1 i⟩)
    have hg2 : geometricPGF p z ^ 2 ≤ 1 := by nlinarith [hg.1, hg.2]
    have hexp : Real.exp (-x) ^ 2 ≤ Real.exp (2 * R) := by
      have hh : -x ≤ R := by linarith [(abs_le.mp hx).1]
      calc
        Real.exp (-x) ^ 2 ≤ Real.exp R ^ 2 := by
          exact pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr hh) 2
        _ = Real.exp (2 * R) := by
          rw [← Real.exp_nat_mul]
          congr 1
    have hprod : ((kappa p lam * Real.exp (-x) / a * geometricPGF p z) ^ 2) *
        (∑ i, w i) ≤ ((kappa p lam * Real.exp (-x) / a * geometricPGF p z) ^ 2) *
          (M * a) := mul_le_mul_of_nonneg_left hsumle (sq_nonneg _)
    have hmainv : ProbabilityTheory.variance D ν / 2 ≤
        (kappa p lam) ^ 2 * geometricPGF p z ^ 2 * M * Real.exp (-x) ^ 2 / (2 * a) := by
      calc
        ProbabilityTheory.variance D ν / 2 ≤
            ((kappa p lam * Real.exp (-x) / a * geometricPGF p z) ^ 2 *
              (∑ i, w i)) / 2 := div_le_div_of_nonneg_right hd (by norm_num)
        _ ≤ ((kappa p lam * Real.exp (-x) / a * geometricPGF p z) ^ 2 *
              (M * a)) / 2 := div_le_div_of_nonneg_right hprod (by norm_num)
        _ = (kappa p lam) ^ 2 * geometricPGF p z ^ 2 * M * Real.exp (-x) ^ 2 /
            (2 * a) := by
          field_simp [ha.ne']
          <;> ring
    have hExpProducts : M * Real.exp (-x) ^ 2 ≤ M * Real.exp (2 * R) :=
      mul_le_mul_of_nonneg_left hexp hM.le
    have hkprod : (kappa p lam) ^ 2 * geometricPGF p z ^ 2 ≤
        (kappa p lam) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hg2 (sq_nonneg _)
    have hproducts : (kappa p lam) ^ 2 * geometricPGF p z ^ 2 * (M * Real.exp (-x) ^ 2) ≤
        (kappa p lam) ^ 2 * 1 * (M * Real.exp (2 * R)) := by
      exact mul_le_mul hkprod hExpProducts
        (mul_nonneg hM.le (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) zero_le_one)
    calc
      ProbabilityTheory.variance D ν / 2 ≤
          (kappa p lam) ^ 2 * geometricPGF p z ^ 2 * M * Real.exp (-x) ^ 2 / (2 * a) := hmainv
      _ = ((kappa p lam) ^ 2 * geometricPGF p z ^ 2 *
          (M * Real.exp (-x) ^ 2)) / (2 * a) := by ring
      _ ≤ ((kappa p lam) ^ 2 * 1 * (M * Real.exp (2 * R))) / (2 * a) :=
        div_le_div_of_nonneg_right hproducts (by positivity)
      _ = (theoremBTaylorCoeff p lam R M) / a := by
        dsimp [theoremBTaylorCoeff]
        ring
  have hTriangle : |(∫ ξ, (∫ bb, F ξ bb ∂ν) ∂μ) -
      Real.exp (-(∫ bb, D bb ∂ν))| ≤
        E0 + (theoremBTaylorCoeff p lam R M) / a := by
    calc
      |(∫ ξ, (∫ bb, F ξ bb ∂ν) ∂μ) - Real.exp (-(∫ bb, D bb ∂ν))| ≤
          |(∫ ξ, (∫ bb, F ξ bb ∂ν) ∂μ) - (∫ bb, Real.exp (-D bb) ∂ν)| +
            |(∫ bb, Real.exp (-D bb) ∂ν) - Real.exp (-(∫ bb, D bb ∂ν))| := by
        exact abs_sub_le _ _ _
      _ ≤ E0 + ProbabilityTheory.variance D ν / 2 := by
        exact add_le_add hmain hTaylor
      _ ≤ E0 + (theoremBTaylorCoeff p lam R M) / a := by
        gcongr
  have hCoeff : 0 ≤ theoremBTaylorCoeff p lam R M := by
    dsimp [theoremBTaylorCoeff]
    positivity
  have hInv : (theoremBTaylorCoeff p lam R M) / a ≤
      theoremBTaylorCoeff p lam R M * a ^ (-R10.observationDecayRate p lam) := by
    have hc := R10.inv_le_observationDecayPower hp hp1 hlam ha ha1
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hc hCoeff
  rw [hmeanD] at hTriangle
  have hneg : -(kappa p lam * Real.exp (-x) *
        ((∑ j ∈ J, weight p lam ((j : ℝ) / (N : ℝ))) / a) *
          (1 - (y : ℝ) * geometricPGF p z)) =
      -(kappa p lam * Real.exp (-x)) *
        ((∑ j ∈ J, weight p lam ((j : ℝ) / (N : ℝ))) / a) *
          (1 - (y : ℝ) * geometricPGF p z) := by
    simp only [neg_mul]
  rw [hneg] at hTriangle
  have hfinal : |(∫ ξ, (∫ bb, F ξ bb ∂ν) ∂μ) -
      Real.exp (-(kappa p lam * Real.exp (-x)) *
        ((∑ j ∈ J, weight p lam ((j : ℝ) / (N : ℝ))) / a) *
          (1 - (y : ℝ) * geometricPGF p z))| ≤
      theoremBTotalDecayCoeff p lam R M * a ^ (-R10.observationDecayRate p lam) +
        R10.jointProductLogCoeff p lam R M * (Real.log a / (N : ℝ)) := by
    calc
      |(∫ ξ, (∫ bb, F ξ bb ∂ν) ∂μ) -
          Real.exp (-(kappa p lam * Real.exp (-x)) *
            ((∑ j ∈ J, weight p lam ((j : ℝ) / (N : ℝ))) / a) *
              (1 - (y : ℝ) * geometricPGF p z))| ≤
          E0 + (theoremBTaylorCoeff p lam R M) / a := hTriangle

      _ ≤ E0 + theoremBTaylorCoeff p lam R M * a ^ (-R10.observationDecayRate p lam) := by
        exact add_le_add (le_refl E0) hInv
      _ = theoremBTotalDecayCoeff p lam R M * a ^ (-R10.observationDecayRate p lam) +
            R10.jointProductLogCoeff p lam R M * (Real.log a / (N : ℝ)) := by
        dsimp [E0, theoremBTotalDecayCoeff]
        ring
  rw [hthin] at hfinal
  simpa only [μ, n, N] using hfinal
