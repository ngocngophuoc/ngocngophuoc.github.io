import Berw.Comparison

namespace Berw

open Filter Set
open scoped Topology

/-- A real polynomial nonpositive on `[0,1]`, with a double root at one, has
nonpositive second derivative there. This is the elementary polynomial form
of the one-sided second-derivative argument used after Lemma 3.2. -/
lemma polynomial_second_deriv_nonpos_of_double_root
    (p : Polynomial ℝ)
    (hnonpos : ∀ z ∈ Icc (0 : ℝ) 1, p.eval z ≤ 0)
    (hone : p.eval 1 = 0)
    (hderiv : p.derivative.eval 1 = 0) :
    p.derivative.derivative.eval 1 ≤ 0 := by
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hone
  have hrroot : r.IsRoot 1 := by
    simpa [hr, Polynomial.derivative_mul] using hderiv
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hrroot
  have hpq : p = (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 * q := by
    rw [hr, hq]
    ring
  have hqle : q.eval 1 ≤ 0 := by
    haveI := nhdsLT_neBot (1 : ℝ)
    have hzero : ∀ᶠ z in 𝓝[<] (1 : ℝ), 0 < z :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    apply le_of_tendsto (x := 𝓝[<] (1 : ℝ))
      (q.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, hzero] with z hz hz0
    have hp' := hnonpos z ⟨hz0.le, hz.le⟩
    simp only [hpq, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp'
    have hsq : 0 < (z - 1) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hz))
    nlinarith
  calc
    p.derivative.derivative.eval 1 = 2 * q.eval 1 := by
      rw [hpq]
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
      <;> ring
    _ ≤ 0 := by linarith

/-- Two polynomial generating functions ordered on `[0,1]`, with equal values
and first derivatives at one, have ordered second derivatives at one. -/
lemma polynomial_second_deriv_le_of_eval_le
    (p q : Polynomial ℝ)
    (hle : ∀ z ∈ Icc (0 : ℝ) 1, p.eval z ≤ q.eval z)
    (hone : p.eval 1 = q.eval 1)
    (hderiv : p.derivative.eval 1 = q.derivative.eval 1) :
    p.derivative.derivative.eval 1 ≤ q.derivative.derivative.eval 1 := by
  have h := polynomial_second_deriv_nonpos_of_double_root (p - q)
    (fun z hz => by simp only [Polynomial.eval_sub, sub_nonpos]; exact hle z hz)
    (by simp [hone])
    (by simp [hderiv])
  simp only [Polynomial.derivative_sub, Polynomial.eval_sub] at h
  linarith

/-- Product rule for the second derivative, evaluated at one. -/
lemma polynomial_second_deriv_mul_one (p q : Polynomial ℝ) :
    (p * q).derivative.derivative.eval 1 =
      p.derivative.derivative.eval 1 * q.eval 1 +
        2 * p.derivative.eval 1 * q.derivative.eval 1 +
        p.eval 1 * q.derivative.derivative.eval 1 := by
  simp [Polynomial.derivative_mul, Polynomial.derivative_add]
  <;> ring

/-- First derivative of a finite product normalized at one: means add. -/
lemma polynomial_deriv_prod_one {ι : Type*} (s : Finset ι)
    (P : ι → Polynomial ℝ) (d : ι → ℝ)
    (hone : ∀ i ∈ s, (P i).eval 1 = 1)
    (hfirst : ∀ i ∈ s, (P i).derivative.eval 1 = d i) :
    (∏ i ∈ s, P i).derivative.eval 1 = ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hone_a : (P a).eval 1 = 1 := hone a (Finset.mem_insert_self a s)
      have hfirst_a : (P a).derivative.eval 1 = d a :=
        hfirst a (Finset.mem_insert_self a s)
      have hone_s : ∀ i ∈ s, (P i).eval 1 = 1 :=
        fun i hi => hone i (Finset.mem_insert_of_mem hi)
      have hfirst_s : ∀ i ∈ s, (P i).derivative.eval 1 = d i :=
        fun i hi => hfirst i (Finset.mem_insert_of_mem hi)
      have hprod : (∏ i ∈ s, P i).eval 1 = 1 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_one hone_s
      rw [Finset.prod_insert ha, Polynomial.derivative_mul]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hone_a, hprod,
        hfirst_a, ih hone_s hfirst_s, Finset.sum_insert ha]
      ring

/-- Exact second derivative of a finite product, normalized at one. -/
lemma polynomial_second_deriv_prod_one {ι : Type*} (s : Finset ι)
    (P : ι → Polynomial ℝ) (d e : ι → ℝ)
    (hone : ∀ i ∈ s, (P i).eval 1 = 1)
    (hfirst : ∀ i ∈ s, (P i).derivative.eval 1 = d i)
    (hsecond : ∀ i ∈ s, (P i).derivative.derivative.eval 1 = e i) :
    (∏ i ∈ s, P i).derivative.derivative.eval 1 =
      (∑ i ∈ s, e i) + (∑ i ∈ s, d i) ^ 2 - ∑ i ∈ s, d i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hone_a : (P a).eval 1 = 1 := hone a (Finset.mem_insert_self a s)
      have hfirst_a : (P a).derivative.eval 1 = d a :=
        hfirst a (Finset.mem_insert_self a s)
      have hsecond_a : (P a).derivative.derivative.eval 1 = e a :=
        hsecond a (Finset.mem_insert_self a s)
      have hone_s : ∀ i ∈ s, (P i).eval 1 = 1 :=
        fun i hi => hone i (Finset.mem_insert_of_mem hi)
      have hfirst_s : ∀ i ∈ s, (P i).derivative.eval 1 = d i :=
        fun i hi => hfirst i (Finset.mem_insert_of_mem hi)
      have hsecond_s : ∀ i ∈ s, (P i).derivative.derivative.eval 1 = e i :=
        fun i hi => hsecond i (Finset.mem_insert_of_mem hi)
      have hprod : (∏ i ∈ s, P i).eval 1 = 1 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_one hone_s
      rw [Finset.prod_insert ha, polynomial_second_deriv_mul_one,
        hone_a, hprod, hfirst_a, hsecond_a,
        polynomial_deriv_prod_one s P d hone_s hfirst_s,
        ih hone_s hfirst_s hsecond_s]
      simp only [Finset.sum_insert ha]
      ring

/-- The cross-term estimate in the independent-product second factorial
moment. Negative terms `-d_i^2` are simply discarded. -/
lemma polynomial_second_deriv_prod_one_le {ι : Type*} (s : Finset ι)
    (P : ι → Polynomial ℝ) (d e : ι → ℝ)
    (hone : ∀ i ∈ s, (P i).eval 1 = 1)
    (hfirst : ∀ i ∈ s, (P i).derivative.eval 1 = d i)
    (hsecond : ∀ i ∈ s, (P i).derivative.derivative.eval 1 = e i) :
    (∏ i ∈ s, P i).derivative.derivative.eval 1 ≤
      (∑ i ∈ s, e i) + (∑ i ∈ s, d i) ^ 2 := by
  rw [polynomial_second_deriv_prod_one s P d e hone hfirst hsecond]
  have hs : 0 ≤ ∑ i ∈ s, d i ^ 2 :=
    Finset.sum_nonneg fun i hi => sq_nonneg (d i)
  linarith

/-- Raw second-moment consequence of the PGF comparison. Here `Q` is the
finite PGF of the dependent population and `P i` are the independent family
PGFs. Adding the first derivative converts factorial to ordinary second
moment. -/
lemma ordinary_second_moment_bound_of_pgf_comparison {ι : Type*}
    (s : Finset ι) (P : ι → Polynomial ℝ) (Q : Polynomial ℝ) (d e : ι → ℝ)
    (hle : ∀ z ∈ Icc (0 : ℝ) 1, Q.eval z ≤ (∏ i ∈ s, P i).eval z)
    (hone_Q : Q.eval 1 = 1)
    (hone_P : ∀ i ∈ s, (P i).eval 1 = 1)
    (hfirst_Q : Q.derivative.eval 1 = ∑ i ∈ s, d i)
    (hfirst_P : ∀ i ∈ s, (P i).derivative.eval 1 = d i)
    (hsecond_P : ∀ i ∈ s, (P i).derivative.derivative.eval 1 = e i) :
    Q.derivative.derivative.eval 1 + Q.derivative.eval 1 ≤
      (∑ i ∈ s, e i) + (∑ i ∈ s, d i) ^ 2 + ∑ i ∈ s, d i := by
  have hprod : (∏ i ∈ s, P i).eval 1 = 1 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_one hone_P
  have hcompare := polynomial_second_deriv_le_of_eval_le Q (∏ i ∈ s, P i)
    hle (by rw [hone_Q, hprod])
    (by rw [hfirst_Q, polynomial_deriv_prod_one s P d hone_P hfirst_P])
  have hprod_bound := polynomial_second_deriv_prod_one_le s P d e
    hone_P hfirst_P hsecond_P
  rw [hfirst_Q]
  linarith

/-- R6, second-moment estimate in polynomial-PGF form. The constants `c`
and `C` play the roles of `B_s - 1` and `B_infty - 1`, respectively. No
probabilistic interface or external assumption is hidden in this statement. -/
lemma R6_second_moment_bound_of_pgf_comparison {ι : Type*}
    (s : Finset ι) (P : ι → Polynomial ℝ) (Q : Polynomial ℝ)
    (d : ι → ℝ) (c C : ℝ)
    (hle : ∀ z ∈ Icc (0 : ℝ) 1, Q.eval z ≤ (∏ i ∈ s, P i).eval z)
    (hone_Q : Q.eval 1 = 1)
    (hone_P : ∀ i ∈ s, (P i).eval 1 = 1)
    (hfirst_Q : Q.derivative.eval 1 = ∑ i ∈ s, d i)
    (hfirst_P : ∀ i ∈ s, (P i).derivative.eval 1 = d i)
    (hsecond_P : ∀ i ∈ s,
      (P i).derivative.derivative.eval 1 = 2 * c * d i)
    (hcC : c ≤ C) (hf : 0 ≤ ∑ i ∈ s, d i) :
    Q.derivative.derivative.eval 1 + Q.derivative.eval 1 ≤
      (∑ i ∈ s, d i) ^ 2 + (2 * C + 1) * ∑ i ∈ s, d i := by
  have h := ordinary_second_moment_bound_of_pgf_comparison s P Q d
    (fun i => 2 * c * d i) hle hone_Q hone_P hfirst_Q hfirst_P hsecond_P
  have he : (∑ i ∈ s, 2 * c * d i) = 2 * c * ∑ i ∈ s, d i := by
    rw [Finset.mul_sum]
  rw [he] at h
  have hmul : 0 ≤ (C - c) * ∑ i ∈ s, d i :=
    mul_nonneg (sub_nonneg.mpr hcC) hf
  nlinarith

end Berw
