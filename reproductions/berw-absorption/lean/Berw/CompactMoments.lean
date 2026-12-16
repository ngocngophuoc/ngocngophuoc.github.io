import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.ContinuousMap.Bounded.Star

/-!
# Joint moment convergence on compact cubes

Polynomial expectations determine weak convergence on a compact cube by
Stone--Weierstrass approximation.  No tightness or analytic-continuation input
is needed on the compact state space.
-/

namespace Berw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators BoundedContinuousFunction Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Uniform approximation controls integrals against a probability measure. -/
lemma dist_integral_le_norm_sub {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K]
    (ρ : Measure K) [IsProbabilityMeasure ρ] (g h : C(K, ℝ)) :
    dist (∫ x, g x ∂ρ) (∫ x, h x ∂ρ) ≤ ‖g - h‖ := by
  have hg : Integrable g ρ := (BoundedContinuousFunction.mkOfCompact g).integrable ρ
  have hh : Integrable h ρ := (BoundedContinuousFunction.mkOfCompact h).integrable ρ
  have hgh : Integrable (g - h) ρ :=
    (BoundedContinuousFunction.mkOfCompact (g - h)).integrable ρ
  rw [Real.dist_eq, ← integral_sub hg hh]
  calc
    |∫ x, (g x - h x) ∂ρ| ≤ ∫ x, |g x - h x| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ _x : K, ‖g - h‖ ∂ρ := by
      apply integral_mono_ae hgh.abs (integrable_const _)
      exact Filter.Eventually.of_forall fun x =>
        (g - h).norm_coe_le_norm x
    _ = ‖g - h‖ := by simp

/-- Convergence on a point-separating subalgebra of continuous functions on a
compact space gives weak convergence of probability measures. -/
theorem tendsto_probabilityMeasure_of_dense_subalgebra
    {K γ : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {l : Filter γ}
    (μs : γ → ProbabilityMeasure K) (μ : ProbabilityMeasure K)
    (A : Subalgebra ℝ C(K, ℝ)) (hsep : A.SeparatesPoints)
    (hA : ∀ g : A, Tendsto (fun n => ∫ x, (g : C(K, ℝ)) x ∂(μs n : Measure K)) l
      (𝓝 (∫ x, (g : C(K, ℝ)) x ∂(μ : Measure K)))) :
    Tendsto μs l (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  let Fc : C(K, ℝ) := F.toContinuousMap
  change Tendsto (fun n => ∫ x, Fc x ∂(μs n : Measure K)) l
    (𝓝 (∫ x, Fc x ∂(μ : Measure K)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    A hsep Fc (ε / 3) (by linarith)
  have hclose := (Metric.tendsto_nhds.mp (hA g) (ε / 3) (by linarith))
  filter_upwards [hclose] with n hn
  have hleft : dist (∫ x, Fc x ∂(μs n : Measure K))
      (∫ x, (g : C(K, ℝ)) x ∂(μs n : Measure K)) ≤ ‖(g : C(K, ℝ)) - Fc‖ := by
    simpa only [dist_comm] using dist_integral_le_norm_sub (μs n : Measure K)
      (g : C(K, ℝ)) Fc
  have hright : dist (∫ x, (g : C(K, ℝ)) x ∂(μ : Measure K))
      (∫ x, Fc x ∂(μ : Measure K)) ≤ ‖(g : C(K, ℝ)) - Fc‖ :=
    dist_integral_le_norm_sub (μ : Measure K) (g : C(K, ℝ)) Fc
  have hleft' : dist (∫ x, Fc x ∂(μs n : Measure K))
      (∫ x, (g : C(K, ℝ)) x ∂(μs n : Measure K)) < ε / 3 := hleft.trans_lt hg
  have hright' : dist (∫ x, (g : C(K, ℝ)) x ∂(μ : Measure K))
      (∫ x, Fc x ∂(μ : Measure K)) < ε / 3 := hright.trans_lt hg
  calc
    dist (∫ x, Fc x ∂(μs n : Measure K)) (∫ x, Fc x ∂(μ : Measure K)) ≤
        dist (∫ x, Fc x ∂(μs n : Measure K))
          (∫ x, (g : C(K, ℝ)) x ∂(μs n : Measure K)) +
        dist (∫ x, (g : C(K, ℝ)) x ∂(μs n : Measure K))
          (∫ x, Fc x ∂(μ : Measure K)) := dist_triangle _ _ _
    _ ≤ dist (∫ x, Fc x ∂(μs n : Measure K))
          (∫ x, (g : C(K, ℝ)) x ∂(μs n : Measure K)) +
        (dist (∫ x, (g : C(K, ℝ)) x ∂(μs n : Measure K))
            (∫ x, (g : C(K, ℝ)) x ∂(μ : Measure K)) +
          dist (∫ x, (g : C(K, ℝ)) x ∂(μ : Measure K))
            (∫ x, Fc x ∂(μ : Measure K))) :=
      add_le_add (le_refl _) (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- The closed real unit interval, as the coordinates of a compact cube. -/
abbrev UnitRealInterval := ↥(Set.Icc (0 : ℝ) 1)

/-- Evaluation of a multivariate polynomial in the continuous coordinate
projections of a compact real cube. -/
noncomputable def unitCubePolynomialAlgHom (δ : Type*) :
    MvPolynomial δ ℝ →ₐ[ℝ] C(δ → UnitRealInterval, ℝ) :=
  MvPolynomial.aeval fun j =>
    ⟨fun x => (x j : ℝ), continuous_subtype_val.comp (continuous_apply j)⟩

lemma unitCubePolynomialAlgHom_apply {δ : Type*} (p : MvPolynomial δ ℝ)
    (x : δ → UnitRealInterval) :
    unitCubePolynomialAlgHom δ p x =
      MvPolynomial.eval (fun j => (x j : ℝ)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [unitCubePolynomialAlgHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
      simp only [map_mul, ContinuousMap.mul_apply, MvPolynomial.eval_mul, hp]
      simp [unitCubePolynomialAlgHom]

/-- The polynomial-evaluation subalgebra on a finite-coordinate cube. -/
noncomputable def unitCubePolynomialSubalgebra (δ : Type*) :
    Subalgebra ℝ C(δ → UnitRealInterval, ℝ) :=
  (unitCubePolynomialAlgHom δ).range

lemma unitCubePolynomialSubalgebra_separatesPoints {δ : Type*} :
    (unitCubePolynomialSubalgebra δ).SeparatesPoints := by
  intro x y hxy
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
  let q : C(δ → UnitRealInterval, ℝ) := unitCubePolynomialAlgHom δ (MvPolynomial.X j)
  refine ⟨q, ?_, ?_⟩
  · exact ⟨q, ⟨MvPolynomial.X j, rfl⟩, rfl⟩
  · intro heq
    apply hj
    apply Subtype.ext
    simpa [q, unitCubePolynomialAlgHom] using heq

/-- All multivariate-polynomial expectation limits, not only convergence of
isolated scalar moments, yield convergence in distribution on a compact cube. -/
theorem tendstoInDistribution_unitCube_of_polynomial_integrals
    {δ γ : Type*} [Countable δ] {Ω : γ → Type*} {Ω' : Type*} {l : Filter γ}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ω')
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (Y : ∀ n, Ω n → δ → UnitRealInterval) (Z : Ω' → δ → UnitRealInterval)
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) (hZ : AEMeasurable Z ν)
    (hp : ∀ p : MvPolynomial δ ℝ,
      Tendsto (fun n => ∫ ω, MvPolynomial.eval (fun j => (Y n ω j : ℝ)) p ∂μ n) l
        (𝓝 (∫ ω, MvPolynomial.eval (fun j => (Z ω j : ℝ)) p ∂ν))) :
    TendstoInDistribution Y l Z μ ν := by
  let P : ∀ n, ProbabilityMeasure (δ → UnitRealInterval) := fun n =>
    ⟨(μ n).map (Y n), Measure.isProbabilityMeasure_map (hY n)⟩
  let Q : ProbabilityMeasure (δ → UnitRealInterval) :=
    ⟨ν.map Z, Measure.isProbabilityMeasure_map hZ⟩
  have hA : ∀ g : unitCubePolynomialSubalgebra δ,
      Tendsto (fun n => ∫ x, (g : C(δ → UnitRealInterval, ℝ)) x ∂(P n : Measure _)) l
        (𝓝 (∫ x, (g : C(δ → UnitRealInterval, ℝ)) x ∂(Q : Measure _))) := by
    rintro ⟨g, p, rfl⟩
    have heq (x : δ → UnitRealInterval) :
        unitCubePolynomialAlgHom δ p x = MvPolynomial.eval (fun j => (x j : ℝ)) p :=
      unitCubePolynomialAlgHom_apply p x
    have hn (n : γ) :
        (∫ x, unitCubePolynomialAlgHom δ p x ∂(P n : Measure _)) =
          ∫ ω, MvPolynomial.eval (fun j => (Y n ω j : ℝ)) p ∂μ n := by
      dsimp [P]
      rw [integral_map (hY n) (unitCubePolynomialAlgHom δ p).continuous.aestronglyMeasurable]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => heq (Y n ω)
    have hq : (∫ x, unitCubePolynomialAlgHom δ p x ∂(Q : Measure _)) =
        ∫ ω, MvPolynomial.eval (fun j => (Z ω j : ℝ)) p ∂ν := by
      dsimp [Q]
      rw [integral_map hZ (unitCubePolynomialAlgHom δ p).continuous.aestronglyMeasurable]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => heq (Z ω)
    change Tendsto (fun n => ∫ x, unitCubePolynomialAlgHom δ p x ∂(P n : Measure _)) l
      (𝓝 (∫ x, unitCubePolynomialAlgHom δ p x ∂(Q : Measure _)))
    simpa only [hn, hq] using hp p
  refine ⟨hY, hZ, ?_⟩
  exact tendsto_probabilityMeasure_of_dense_subalgebra P Q
    (unitCubePolynomialSubalgebra δ) unitCubePolynomialSubalgebra_separatesPoints hA

/-- The bounded exponential of a real number, clamped only on the negative
side so that its range is `[0,1]`. -/
noncomputable def cubeExpNeg (x : ℝ) : UnitRealInterval :=
  ⟨Real.exp (-(max x 0)),
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩⟩

@[simp] lemma cubeExpNeg_coe (x : ℝ) :
    (cubeExpNeg x : ℝ) = Real.exp (-(max x 0)) := rfl

lemma cubeExpNeg_coe_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (cubeExpNeg x : ℝ) = Real.exp (-x) := by
  simp [cubeExpNeg, max_eq_left hx]

lemma continuous_cubeExpNeg : Continuous cubeExpNeg := by
  apply Continuous.subtype_mk
  exact Real.continuous_exp.comp ((continuous_id.max continuous_const).neg)

/-- Coordinatewise bounded exponential map from a real vector to the cube. -/
noncomputable def cubeCoordinates {δ : Type*} (X : δ → ℝ) : δ → UnitRealInterval :=
  fun j => cubeExpNeg (X j)

lemma continuous_cubeCoordinates {δ : Type*} :
    Continuous (fun X : δ → ℝ => cubeCoordinates X) := by
  apply continuous_pi
  intro j
  exact continuous_cubeExpNeg.comp (continuous_apply j)

lemma cubeExpNeg_prod_pow_eq_exp {δ : Type*} [Fintype δ]
    (X : δ → ℝ) (hX : ∀ j, 0 ≤ X j) (q : δ →₀ ℕ) :
    q.prod (fun j e => (cubeExpNeg (X j) : ℝ) ^ e) =
      Real.exp (-∑ j, (q j : ℝ) * X j) := by
  classical
  rw [q.prod_fintype (fun j e => (cubeExpNeg (X j) : ℝ) ^ e) (by simp)]
  calc
    (∏ j, (cubeExpNeg (X j) : ℝ) ^ q j) =
        ∏ j, Real.exp ((q j : ℝ) * (-X j)) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [cubeExpNeg_coe_of_nonneg (hX j)]
      symm
      simpa using Real.exp_nat_mul (-X j) (q j)
    _ = Real.exp (∑ j, (q j : ℝ) * (-X j)) := by
      simpa using (Real.exp_sum Finset.univ (fun j => (q j : ℝ) * (-X j))).symm
    _ = Real.exp (-∑ j, (q j : ℝ) * X j) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]

/-- **Nonnegative joint Laplace transforms determine convergence in
distribution.** Integer multipliers give every joint moment after the bounded
change of variables `y_j = exp (-x_j)`; Stone--Weierstrass on the compact cube
does the rest. -/
theorem tendstoInDistribution_cubeCoordinates_of_nonneg_joint_laplace
    {δ γ : Type*} [Fintype δ] {Ω : γ → Type*} {Ω' : Type*} {l : Filter γ}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ω')
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (X : ∀ n, Ω n → δ → ℝ) (Z : Ω' → δ → ℝ)
    (hX : ∀ n, AEMeasurable (X n) (μ n)) (hZ : AEMeasurable Z ν)
    (hX0 : ∀ n ω j, 0 ≤ X n ω j) (hZ0 : ∀ ω j, 0 ≤ Z ω j)
    (hlaplace : ∀ u : δ → ℝ, (∀ j, 0 ≤ u j) →
      Tendsto (fun n => ∫ ω, Real.exp (-∑ j, u j * X n ω j) ∂μ n) l
        (𝓝 (∫ ω, Real.exp (-∑ j, u j * Z ω j) ∂ν))) :
    TendstoInDistribution (fun n ω => cubeCoordinates (X n ω)) l
      (fun ω => cubeCoordinates (Z ω)) μ ν := by
  let Y : ∀ n, Ω n → δ → UnitRealInterval := fun n ω => cubeCoordinates (X n ω)
  let T : Ω' → δ → UnitRealInterval := fun ω => cubeCoordinates (Z ω)
  have hY : ∀ n, AEMeasurable (Y n) (μ n) := fun n =>
    continuous_cubeCoordinates.measurable.comp_aemeasurable (hX n)
  have hT : AEMeasurable T ν := continuous_cubeCoordinates.measurable.comp_aemeasurable hZ
  have hmono (q : δ →₀ ℕ) :
      Tendsto (fun n => ∫ ω, q.prod (fun j e =>
        ((Y n ω j : UnitRealInterval) : ℝ) ^ e) ∂μ n) l
      (𝓝 (∫ ω, q.prod (fun j e => ((T ω j : UnitRealInterval) : ℝ) ^ e) ∂ν)) := by
    have h := hlaplace (fun j => (q j : ℝ)) (fun j => Nat.cast_nonneg _)
    have hn : (fun n => ∫ ω, q.prod (fun j e =>
        ((Y n ω j : UnitRealInterval) : ℝ) ^ e) ∂μ n) =
        (fun n => ∫ ω, Real.exp (-∑ j, (q j : ℝ) * X n ω j) ∂μ n) := by
      funext n
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => cubeExpNeg_prod_pow_eq_exp (X n ω) (hX0 n ω) q
    have hq : (∫ ω, q.prod (fun j e => ((T ω j : UnitRealInterval) : ℝ) ^ e) ∂ν) =
        ∫ ω, Real.exp (-∑ j, (q j : ℝ) * Z ω j) ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => cubeExpNeg_prod_pow_eq_exp (Z ω) (hZ0 ω) q
    simpa only [hn, hq] using h
  have hintμ (p : MvPolynomial δ ℝ) (n : γ) :
      Integrable (fun ω => MvPolynomial.eval (fun j => ((Y n ω j : UnitRealInterval) : ℝ)) p)
        (μ n) := by
    let F : C(δ → UnitRealInterval, ℝ) := unitCubePolynomialAlgHom δ p
    have hmeas : AEStronglyMeasurable
        (fun ω => MvPolynomial.eval (fun j => ((Y n ω j : UnitRealInterval) : ℝ)) p)
        (μ n) := by
      have hcomp : AEStronglyMeasurable (fun ω => F (Y n ω)) (μ n) :=
        (F.continuous.aestronglyMeasurable).comp_aemeasurable (hY n)
      simpa only [F, unitCubePolynomialAlgHom_apply] using hcomp
    apply Integrable.of_bound hmeas ‖F‖
    filter_upwards [] with ω
    rw [← unitCubePolynomialAlgHom_apply]
    exact F.norm_coe_le_norm (Y n ω)
  have hintν (p : MvPolynomial δ ℝ) :
      Integrable (fun ω => MvPolynomial.eval (fun j => ((T ω j : UnitRealInterval) : ℝ)) p)
        ν := by
    let F : C(δ → UnitRealInterval, ℝ) := unitCubePolynomialAlgHom δ p
    have hmeas : AEStronglyMeasurable
        (fun ω => MvPolynomial.eval (fun j => ((T ω j : UnitRealInterval) : ℝ)) p) ν := by
      have hcomp : AEStronglyMeasurable (fun ω => F (T ω)) ν :=
        (F.continuous.aestronglyMeasurable).comp_aemeasurable hT
      simpa only [F, unitCubePolynomialAlgHom_apply] using hcomp
    apply Integrable.of_bound hmeas ‖F‖
    filter_upwards [] with ω
    rw [← unitCubePolynomialAlgHom_apply]
    exact F.norm_coe_le_norm (T ω)
  have hp : ∀ p : MvPolynomial δ ℝ,
      Tendsto (fun n => ∫ ω, MvPolynomial.eval
        (fun j => ((Y n ω j : UnitRealInterval) : ℝ)) p ∂μ n) l
      (𝓝 (∫ ω, MvPolynomial.eval (fun j => ((T ω j : UnitRealInterval) : ℝ)) p ∂ν)) := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial q r =>
        simpa only [MvPolynomial.eval_monomial, integral_const_mul] using (hmono q).const_mul r
    | add p q hp hq =>
        have hn : (fun n => ∫ ω, MvPolynomial.eval
            (fun j => ((Y n ω j : UnitRealInterval) : ℝ)) (p + q) ∂μ n) =
            (fun n => (∫ ω, MvPolynomial.eval
              (fun j => ((Y n ω j : UnitRealInterval) : ℝ)) p ∂μ n) +
            ∫ ω, MvPolynomial.eval (fun j => ((Y n ω j : UnitRealInterval) : ℝ)) q ∂μ n) := by
          funext n
          simp only [map_add]
          rw [integral_add (hintμ p n) (hintμ q n)]
        have hlim : (∫ ω, MvPolynomial.eval
            (fun j => ((T ω j : UnitRealInterval) : ℝ)) (p + q) ∂ν) =
            (∫ ω, MvPolynomial.eval (fun j => ((T ω j : UnitRealInterval) : ℝ)) p ∂ν) +
            ∫ ω, MvPolynomial.eval (fun j => ((T ω j : UnitRealInterval) : ℝ)) q ∂ν := by
          simp only [map_add]
          rw [integral_add (hintν p) (hintν q)]
        rw [hn, hlim]
        exact hp.add hq
  exact tendstoInDistribution_unitCube_of_polynomial_integrals μ ν Y T hY hT hp

/-- Bounded continuous expectations under convergence in distribution, with
source probability spaces varying along the filter. -/
lemma tendsto_integral_bcf_of_tendstoInDistribution
    {γ E : Type*} {Ω : γ → Type*} {Ω' : Type*} {l : Filter γ}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ω')
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z μ ν) (F : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (X n ω) ∂μ n) l (𝓝 (∫ ω, F (Z ω) ∂ν)) := by
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto F
  simp only [ProbabilityMeasure.coe_mk] at ht
  have heq : (fun n => ∫ r, F r ∂(μ n).map (X n)) =
      (fun n => ∫ ω, F (X n ω) ∂μ n) := by
    funext n
    exact integral_map (h.forall_aemeasurable n) F.continuous.aestronglyMeasurable
  rw [heq, integral_map h.aemeasurable_limit F.continuous.aestronglyMeasurable] at ht
  exact ht

/-- Vectors with nonnegative coordinates, with their subspace topology and
Borel structure. -/
abbrev NonnegativeRealVector (δ : Type*) := {X : δ → ℝ // ∀ j, 0 ≤ X j}

/-- The zero vector belongs to the nonnegative orthant. -/
instance nonnegativeRealVector_zero {δ : Type*} : Zero (NonnegativeRealVector δ) :=
  ⟨⟨fun _ => 0, fun _ => le_rfl⟩⟩

/-- The ambient sup norm on a finite nonnegative vector. -/
noncomputable instance nonnegativeRealVector_norm {δ : Type*} [Fintype δ] :
    Norm (NonnegativeRealVector δ) := ⟨fun x => ‖x.1‖⟩

lemma dist_zero_nonnegativeRealVector {δ : Type*} [Fintype δ]
    (x : NonnegativeRealVector δ) : dist x 0 = ‖x‖ := by
  change dist x.1 (0 : δ → ℝ) = ‖x.1‖
  exact dist_zero_right x.1

lemma isClosed_nonnegativeRealVector {δ : Type*} [Finite δ] :
    IsClosed {X : δ → ℝ | ∀ j, 0 ≤ X j} := by
  rw [show {X : δ → ℝ | ∀ j, 0 ≤ X j} = ⋂ j, {X : δ → ℝ | 0 ≤ X j} by ext; simp]
  exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)

instance nonnegativeRealVector_polish {δ : Type*} [Finite δ] :
    PolishSpace (NonnegativeRealVector δ) :=
  isClosed_nonnegativeRealVector.polishSpace

instance nonnegativeRealVector_proper {δ : Type*} [Fintype δ] :
    ProperSpace (NonnegativeRealVector δ) :=
  ProperSpace.of_isClosed isClosed_nonnegativeRealVector

/-- A bounded continuous exponential coordinate on the nonnegative orthant. -/
noncomputable def nonnegExpCoordinateBCF {δ : Type*} (j : δ) :
    NonnegativeRealVector δ →ᵇ ℝ := by
  apply BoundedContinuousFunction.mkOfBound
    ⟨fun x => (cubeExpNeg (x.1 j) : ℝ), by
      have h : Continuous (fun x : NonnegativeRealVector δ => cubeExpNeg (x.1 j)) :=
        (continuous_cubeExpNeg.comp
          (continuous_apply j : Continuous (fun X : δ → ℝ => X j))).comp continuous_subtype_val
      exact continuous_subtype_val.comp h⟩
    2
  intro x y
  have hx := (cubeExpNeg (x.1 j)).2
  have hy := (cubeExpNeg (y.1 j)).2
  rw [Real.dist_eq]
  have h0x : 0 ≤ (cubeExpNeg (x.1 j) : ℝ) := hx.1
  have h1x : (cubeExpNeg (x.1 j) : ℝ) ≤ 1 := hx.2
  have h0y : 0 ≤ (cubeExpNeg (y.1 j) : ℝ) := hy.1
  have h1y : (cubeExpNeg (y.1 j) : ℝ) ≤ 1 := hy.2
  rw [abs_le]
  constructor
  · change (-2 : ℝ) ≤ (cubeExpNeg (x.1 j) : ℝ) - (cubeExpNeg (y.1 j) : ℝ)
    linarith
  · change (cubeExpNeg (x.1 j) : ℝ) - (cubeExpNeg (y.1 j) : ℝ) ≤ 2
    linarith

/-- Polynomials in the bounded exponential coordinates on the nonnegative
real orthant. -/
noncomputable def nonnegLaplacePolynomialAlgHom (δ : Type*) :
    MvPolynomial δ ℝ →ₐ[ℝ] (NonnegativeRealVector δ →ᵇ ℝ) :=
  MvPolynomial.aeval nonnegExpCoordinateBCF

lemma nonnegLaplacePolynomialAlgHom_apply {δ : Type*} (p : MvPolynomial δ ℝ)
    (x : NonnegativeRealVector δ) :
    nonnegLaplacePolynomialAlgHom δ p x =
      unitCubePolynomialAlgHom δ p (cubeCoordinates x.1) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [nonnegLaplacePolynomialAlgHom, unitCubePolynomialAlgHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
      change nonnegLaplacePolynomialAlgHom δ (p * MvPolynomial.X j) x = _
      rw [map_mul, map_mul]
      simp only [BoundedContinuousFunction.mul_apply, ContinuousMap.mul_apply]
      rw [hp]
      congr 1
      have hleft : nonnegLaplacePolynomialAlgHom δ (MvPolynomial.X j) =
          nonnegExpCoordinateBCF j := MvPolynomial.aeval_X nonnegExpCoordinateBCF j
      rw [hleft]
      change (nonnegExpCoordinateBCF j) x =
        (unitCubePolynomialAlgHom δ (MvPolynomial.X j)) (cubeCoordinates x.1)
      simp only [unitCubePolynomialAlgHom, MvPolynomial.aeval_X]
      rfl

/-- Range of exponential polynomials as a real star subalgebra. -/
noncomputable def nonnegLaplacePolynomialStarSubalgebra (δ : Type*) :
    StarSubalgebra ℝ (NonnegativeRealVector δ →ᵇ ℝ) :=
  ⟨(nonnegLaplacePolynomialAlgHom δ).range, by
    intro x hx
    have hstar : star x = x := by
      ext y
      simp only [BoundedContinuousFunction.star_apply, star_trivial]
    rwa [hstar]⟩

lemma nonnegLaplacePolynomial_separatesPoints {δ : Type*} :
    ((nonnegLaplacePolynomialStarSubalgebra δ).map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨j, hj⟩ : ∃ j, x.1 j ≠ y.1 j := by
    by_contra h
    push_neg at h
    exact hxy (Subtype.ext (funext h))
  let q : NonnegativeRealVector δ →ᵇ ℝ :=
    nonnegLaplacePolynomialAlgHom δ (MvPolynomial.X j)
  refine ⟨(BoundedContinuousFunction.toContinuousMapStarₐ ℝ) q, ?_, ?_⟩
  · refine ⟨(BoundedContinuousFunction.toContinuousMapStarₐ ℝ) q,
      ⟨q, ⟨MvPolynomial.X j, rfl⟩, rfl⟩, rfl⟩
  · intro heq
    apply hj
    have hmax : max (x.1 j) 0 = max (y.1 j) 0 := by
      simpa [q, nonnegLaplacePolynomialAlgHom, nonnegExpCoordinateBCF,
        unitCubePolynomialAlgHom] using heq
    rw [max_eq_left (x.2 j), max_eq_left (y.2 j)] at hmax
    exact hmax

/-- **Tight nonnegative joint Laplace convergence criterion.** On the
nonnegative orthant, convergence of all nonnegative joint Laplace transforms
and tightness imply weak convergence. -/
theorem tendsto_probabilityMeasure_nonnegativeVector_of_laplace_of_tight
    {δ : Type*} [Fintype δ]
    (μs : ℕ → ProbabilityMeasure (NonnegativeRealVector δ))
    (μ : ProbabilityMeasure (NonnegativeRealVector δ))
    (htight : IsTightMeasureSet {ρ : Measure (NonnegativeRealVector δ) |
      ∃ n, (μs n : Measure _) = ρ})
    (hlaplace : ∀ u : δ → ℝ, (∀ j, 0 ≤ u j) →
      Tendsto (fun n => ∫ x : NonnegativeRealVector δ,
        Real.exp (-∑ j, u j * x.1 j) ∂(μs n : Measure _)) atTop
        (𝓝 (∫ x : NonnegativeRealVector δ,
          Real.exp (-∑ j, u j * x.1 j) ∂(μ : Measure _)))) :
    Tendsto μs atTop (𝓝 μ) := by
  have hcube : TendstoInDistribution
      (fun n (x : NonnegativeRealVector δ) => cubeCoordinates x.1) atTop
      (fun x : NonnegativeRealVector δ => cubeCoordinates x.1)
      (fun n => (μs n : Measure _)) (μ : Measure _) := by
    apply tendstoInDistribution_cubeCoordinates_of_nonneg_joint_laplace
      (X := fun n (x : NonnegativeRealVector δ) => x.1)
      (Z := fun x : NonnegativeRealVector δ => x.1)
      (μ := fun n => (μs n : Measure _)) (ν := (μ : Measure _))
    · exact fun n => continuous_subtype_val.measurable.aemeasurable
    · exact continuous_subtype_val.measurable.aemeasurable
    · exact fun n x j => x.2 j
    · exact fun x j => x.2 j
    · exact hlaplace
  apply ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ htight
    (A := nonnegLaplacePolynomialStarSubalgebra δ)
    nonnegLaplacePolynomial_separatesPoints
  intro g hg
  obtain ⟨p, rfl⟩ := hg
  have ht := tendsto_integral_bcf_of_tendstoInDistribution
    (X := fun n (x : NonnegativeRealVector δ) => cubeCoordinates x.1)
    (Z := fun x : NonnegativeRealVector δ => cubeCoordinates x.1)
    (fun n => (μs n : Measure _)) (μ : Measure _) hcube
    (BoundedContinuousFunction.mkOfCompact (unitCubePolynomialAlgHom δ p))
  change Tendsto (fun n => ∫ x : NonnegativeRealVector δ,
    nonnegLaplacePolynomialAlgHom δ p x ∂(μs n : Measure _)) atTop
    (𝓝 (∫ x : NonnegativeRealVector δ,
      nonnegLaplacePolynomialAlgHom δ p x ∂(μ : Measure _)))
  simpa only [BoundedContinuousFunction.mkOfCompact_apply,
    nonnegLaplacePolynomialAlgHom_apply] using ht

/-- Package a pointwise nonnegative real vector as a subtype element. -/
noncomputable def nonnegativeRealVectorOf {δ : Type*} (X : δ → ℝ)
    (hX : ∀ j, 0 ≤ X j) : NonnegativeRealVector δ := ⟨X, hX⟩

/-- Scalar tight count bounds mixed with a pointwise norm domination give
tightness of the boxed vector laws. -/
theorem isTightMeasureSet_nonnegativeVector_of_bounded_count
    {δ : Type*} [Fintype δ] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → δ → ℝ) (N : ∀ n, Ω n → ℝ)
    (hX : ∀ n, Measurable (X n))
    (hX0 : ∀ n ω j, 0 ≤ X n ω j) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ n ω, ‖nonnegativeRealVectorOf (X n ω) (hX0 n ω)‖ ≤ C * N n ω)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n,
      (μ n).real {ω | K < N n ω} ≤ ε) :
    IsTightMeasureSet {ρ : Measure (NonnegativeRealVector δ) | ∃ n,
      ρ = (μ n).map (fun ω => nonnegativeRealVectorOf (X n ω) (hX0 n ω))} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hεtop : ε = ∞
  · exact ⟨Metric.closedBall 0 0, isCompact_closedBall _ _, by simp [hεtop]⟩
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  obtain ⟨K, hK⟩ := htail ε.toReal hεreal
  refine ⟨Metric.closedBall 0 (C * K), isCompact_closedBall _ _, ?_⟩
  intro ρ hρ
  obtain ⟨n, rfl⟩ := hρ
  apply (ENNReal.toReal_le_toReal (by finiteness) hεtop).1
  have hXb : Measurable
      (fun ω => nonnegativeRealVectorOf (X n ω) (hX0 n ω)) :=
    (hX n).subtype_mk
  rw [Measure.map_apply hXb measurableSet_closedBall.compl]
  change (μ n).real
    ((fun ω => nonnegativeRealVectorOf (X n ω) (hX0 n ω)) ⁻¹'
      (Metric.closedBall 0 (C * K))ᶜ) ≤ ε.toReal
  have hsub : (fun ω => nonnegativeRealVectorOf (X n ω) (hX0 n ω)) ⁻¹'
      (Metric.closedBall 0 (C * K))ᶜ ⊆ {ω | K < N n ω} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_nonnegativeRealVector, not_le] at hω
    have hnorm := hbound n ω
    by_contra hn
    have hnle : N n ω ≤ K := le_of_not_gt hn
    have hle : ‖nonnegativeRealVectorOf (X n ω) (hX0 n ω)‖ ≤ C * K :=
      hnorm.trans (mul_le_mul_of_nonneg_left hnle hC.le)
    exact (not_lt_of_ge hle) hω
  exact (measureReal_mono hsub).trans (hK n)

/-- Random-variable form of the tight joint Laplace criterion. -/
theorem tendstoInDistribution_nonnegative_of_joint_laplace_of_tight
    {δ : Type*} [Fintype δ] {Ω : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ω')
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (X : ∀ n, Ω n → δ → ℝ) (Z : Ω' → δ → ℝ)
    (hX : ∀ n, AEMeasurable (X n) (μ n)) (hZ : AEMeasurable Z ν)
    (hX0 : ∀ n ω j, 0 ≤ X n ω j) (hZ0 : ∀ ω j, 0 ≤ Z ω j)
    (htight : IsTightMeasureSet {ρ : Measure (NonnegativeRealVector δ) | ∃ n,
      ρ = (μ n).map (fun ω => nonnegativeRealVectorOf (X n ω) (hX0 n ω))})
    (hlaplace : ∀ u : δ → ℝ, (∀ j, 0 ≤ u j) →
      Tendsto (fun n => ∫ ω, Real.exp (-∑ j, u j * X n ω j) ∂μ n) atTop
        (𝓝 (∫ ω, Real.exp (-∑ j, u j * Z ω j) ∂ν))) :
    TendstoInDistribution X atTop Z μ ν := by
  let Xb : ∀ n, Ω n → NonnegativeRealVector δ := fun n ω =>
    nonnegativeRealVectorOf (X n ω) (hX0 n ω)
  let Zb : Ω' → NonnegativeRealVector δ := fun ω =>
    nonnegativeRealVectorOf (Z ω) (hZ0 ω)
  have hXb : ∀ n, AEMeasurable (Xb n) (μ n) := by
    intro n
    exact (hX n).subtype_mk
  have hZb : AEMeasurable Zb ν := hZ.subtype_mk
  let P : ∀ n, ProbabilityMeasure (NonnegativeRealVector δ) := fun n =>
    ⟨(μ n).map (Xb n), Measure.isProbabilityMeasure_map (hXb n)⟩
  let Q : ProbabilityMeasure (NonnegativeRealVector δ) :=
    ⟨ν.map Zb, Measure.isProbabilityMeasure_map hZb⟩
  have hQP : Tendsto P atTop (𝓝 Q) := by
    apply tendsto_probabilityMeasure_nonnegativeVector_of_laplace_of_tight P Q
    · change IsTightMeasureSet {ρ : Measure (NonnegativeRealVector δ) |
        ∃ n, (μ n).map (Xb n) = ρ}
      have hs : {ρ : Measure (NonnegativeRealVector δ) | ∃ n, (μ n).map (Xb n) = ρ} =
          {ρ : Measure (NonnegativeRealVector δ) | ∃ n, ρ = (μ n).map (Xb n)} := by
        ext ρ
        simp only [Set.mem_setOf_eq]
        exact exists_congr fun n => eq_comm
      rw [hs]
      simpa only [Xb] using htight
    · intro u hu
      have hF : Measurable (fun x : NonnegativeRealVector δ =>
          Real.exp (-∑ j, u j * x.1 j)) := by
        have hc : Continuous (fun x : NonnegativeRealVector δ => ∑ j, u j * x.1 j) := by
          apply continuous_finset_sum
          intro j hj
          exact continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
        exact (Real.continuous_exp.comp hc.neg).measurable
      have hn : (fun n => ∫ x : NonnegativeRealVector δ,
          Real.exp (-∑ j, u j * x.1 j) ∂(P n : Measure _)) =
          (fun n => ∫ ω, Real.exp (-∑ j, u j * X n ω j) ∂μ n) := by
        funext n
        dsimp [P]
        exact integral_map (hXb n) hF.aestronglyMeasurable
      have hq : (∫ x : NonnegativeRealVector δ,
          Real.exp (-∑ j, u j * x.1 j) ∂(Q : Measure _)) =
          ∫ ω, Real.exp (-∑ j, u j * Z ω j) ∂ν := by
        dsimp [Q]
        exact integral_map hZb hF.aestronglyMeasurable
      simpa only [hn, hq] using hlaplace u hu
  have hd : TendstoInDistribution Xb atTop Zb μ ν := ⟨hXb, hZb, hQP⟩
  exact hd.continuous_comp continuous_subtype_val

end Berw

#print axioms Berw.tendstoInDistribution_nonnegative_of_joint_laplace_of_tight
#print axioms Berw.tendsto_probabilityMeasure_nonnegativeVector_of_laplace_of_tight
#print axioms Berw.nonnegLaplacePolynomial_separatesPoints
#print axioms Berw.tendsto_integral_bcf_of_tendstoInDistribution
#print axioms Berw.tendstoInDistribution_cubeCoordinates_of_nonneg_joint_laplace
#print axioms Berw.cubeExpNeg_prod_pow_eq_exp
#print axioms Berw.dist_integral_le_norm_sub
#print axioms Berw.tendsto_probabilityMeasure_of_dense_subalgebra
#print axioms Berw.unitCubePolynomialAlgHom_apply
#print axioms Berw.unitCubePolynomialSubalgebra_separatesPoints
#print axioms Berw.tendstoInDistribution_unitCube_of_polynomial_integrals
