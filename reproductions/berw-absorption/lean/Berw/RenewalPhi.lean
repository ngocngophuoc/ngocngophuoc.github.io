import Berw.Renewal

/-! Algebraic substitution at `B∞ = (1-p)⁻¹` in Lemma 4.1, Step 3. -/

namespace Berw

open scoped BigOperators Topology
open Filter

/-- `g(z)=(1-p)z/(1-pz)`, the positive geometric PGF in the manuscript. -/
noncomputable def geometricPGF (p z : ℝ) : ℝ := (1 - p) * z / (1 - p * z)

/-- The exact identity `(1-z)/(1+(1-z)(B∞-1)) = (1-p)(1-g(z))`. -/
lemma B_infty_geometric_identity {p z : ℝ} (hp : p ≠ 1) (hpz : 1 - p * z ≠ 0) :
    (1 - z) / (1 + (1 - z) * ((1 - p)⁻¹ - 1)) =
      (1 - p) * (1 - geometricPGF p z) := by
  have hp0 : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hpz' : 1 - z * p ≠ 0 := by rwa [mul_comm z p]
  have hden : 1 + (1 - z) * ((1 - p)⁻¹ - 1) = (1 - p * z) / (1 - p) := by
    field_simp [hp0]
    ring
  rw [hden]
  unfold geometricPGF
  field_simp [hp0, hpz, hpz']
  ring


/-- The denominator in the explicit family PGF tends to its `B∞` value. -/
lemma tendsto_Phi_denominator {b : ℝ} (hb : 0 ≤ b) {m : ℕ}
    (hp : (m : ℝ) * b < 1) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 + (1 - z) * (B b m n - 1)) atTop
      (𝓝 (1 + (1 - z) * ((1 - (m : ℝ) * b)⁻¹ - 1))) := by
  exact tendsto_const_nhds.add (((tendsto_B hb hp).sub_const 1).const_mul (1 - z))

end Berw
