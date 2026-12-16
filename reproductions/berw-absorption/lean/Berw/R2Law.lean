import Berw.R2Explicit
import Mathlib.Probability.Moments.ComplexMGF

/-!
# R2: identification of the actual half-parameter limiting law

The file `Berw.R2Explicit` computes the real MGF of the actual R23 limit at
`p = 1/2` and identifies it with the MGF of the absolute value of a centred
variance-two Gaussian.  Here we use analyticity of the complex MGF and
uniqueness of the characteristic function to upgrade that numerical identity
to equality of the two image measures.  No switched-window convergence input
is used.
-/

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder Set

namespace Berw

/-- The real MGF equality from R2, written in the standard probability API. -/
lemma actual_R2_half_mgf_eq_gaussian_abs :
    mgf (fullLimit R2HalfParameter) (fullMeasure R2HalfParameter) =
      mgf (fun x : ℝ => |x|) (gaussianReal 0 2) := by
  funext t
  exact actual_R2_half_mgf_eq_gaussian t

/-- Every real exponential moment of the actual R2 limit exists, so the
interior of its MGF domain is the whole real line. -/
lemma actual_R2_half_integrableExpSet :
    integrableExpSet (fullLimit R2HalfParameter) (fullMeasure R2HalfParameter) =
      Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact actual_R2_half_mgf_integrable t

/-- The complex MGFs agree on the whole complex plane.  The real-line MGF
identity first propagates analytically to the vertical strip over the interior
of the integrability domain; by `actual_R2_half_integrableExpSet`, that strip
is all of `ℂ`. -/
lemma actual_R2_half_complexMGF_eq_gaussian_abs :
    complexMGF (fullLimit R2HalfParameter) (fullMeasure R2HalfParameter) =
      complexMGF (fun x : ℝ => |x|) (gaussianReal 0 2) := by
  funext z
  apply eqOn_complexMGF_of_mgf actual_R2_half_mgf_eq_gaussian_abs
  rw [actual_R2_half_integrableExpSet]
  simp

/-- The actual full-history limit at `p = 1/2` has exactly the law of the
absolute value under `gaussianReal 0 2`. -/
theorem actual_R2_half_identDistrib :
    IdentDistrib (fullLimit R2HalfParameter) (fun x : ℝ => |x|)
      (fullMeasure R2HalfParameter) (gaussianReal 0 2) := by
  have hX : AEMeasurable (fullLimit R2HalfParameter)
      (fullMeasure R2HalfParameter) :=
    (stronglyMeasurable_fullLimit R2HalfParameter).aemeasurable
  have hY : AEMeasurable (fun x : ℝ => |x|) (gaussianReal 0 2) :=
    measurable_abs.aemeasurable
  refine ⟨hX, hY, ?_⟩
  exact Measure.ext_of_complexMGF_eq hX hY
    actual_R2_half_complexMGF_eq_gaussian_abs

/-- Equality of the two actual image measures on `ℝ`. -/
theorem actual_R2_half_map_eq_gaussian_abs :
    (fullMeasure R2HalfParameter).map (fullLimit R2HalfParameter) =
      (gaussianReal 0 2).map (fun x : ℝ => |x|) :=
  actual_R2_half_identDistrib.map_eq

/-- In particular, the two CDFs agree at every real level. -/
theorem actual_R2_half_cdf_eq_gaussian_abs (x : ℝ) :
    (fullMeasure R2HalfParameter) {ω | fullLimit R2HalfParameter ω ≤ x} =
      (gaussianReal 0 2) {y : ℝ | |y| ≤ x} := by
  simpa only [Set.mem_ofPred_eq, Set.Iic, Set.preimage] using
    actual_R2_half_identDistrib.measure_mem_eq (s := Set.Iic x) measurableSet_Iic

/-- Integrability in every `MemLp` class is transported by the law
identification, rather than assumed separately. -/
theorem actual_R2_half_memLp_iff (q : ℝ≥0∞) :
    MemLp (fullLimit R2HalfParameter) q (fullMeasure R2HalfParameter) ↔
      MemLp (fun x : ℝ => |x|) q (gaussianReal 0 2) :=
  actual_R2_half_identDistrib.memLp_iff

#print axioms actual_R2_half_complexMGF_eq_gaussian_abs
#print axioms actual_R2_half_identDistrib
#print axioms actual_R2_half_map_eq_gaussian_abs
#print axioms actual_R2_half_cdf_eq_gaussian_abs
#print axioms actual_R2_half_memLp_iff

end Berw
