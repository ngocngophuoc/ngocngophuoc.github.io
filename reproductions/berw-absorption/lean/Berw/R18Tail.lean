import Berw.R18LeftAsymptotic
import Berw.SwitchedRightTail

/-!
# The uniform two-sided R18 tail on the actual switched coupling

The continuous root is shared between the two estimates.  The finite tilt
root needed by the left estimate is constructed at every memory length.  The
event is the direct extended-line presentation of `|L_m| > x`, including
nonabsorption in the strict right tail.
-/

open scoped BigOperators ENNReal NNReal Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Preorder Set

namespace Berw

set_option autoImplicit false

/-- **Lemma 5.3, two-sided tail.**  The displayed union is exactly
`|L_m| > x` for a finite real absorption fluctuation.  A path which never
absorbs belongs to the strict right tail.  Constants and cutoff depend only
on `p` and `theta`, with the canonical continuous root constructed from `p`. -/
theorem exists_uniform_switched_absorption_twoSided_bound {p : I}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ lam K m₀, 0 < lam ∧ (p : ℝ) * (Real.exp lam - 1) = lam ∧
      0 ≤ K ∧ ∀ {x : ℝ} {m : ℕ},
        m₀ ≤ m → 0 ≤ x →
        (switchedCouplingMeasure p m).real {z |
          switchedRescaledAbsorption p lam m z.2 < ((-x : ℝ) : WithTop ℝ) ∨
            (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2} ≤
          K * Real.exp (-θ * x) := by
  obtain ⟨C, hC, hleft⟩ :=
    exists_uniform_switched_leftAbsorption_exp_bound_all hp₀ hp₁ hθ₀ hθ₁
  obtain ⟨lam, D, m₀, hlam, hlamroot, hD, hright⟩ :=
    exists_uniform_switched_rightAbsorption_bound_canonical hp₀ hp₁ hθ₀ hθ₁
  refine ⟨lam, C + D, max 3 m₀, hlam, hlamroot, add_nonneg hC hD, ?_⟩
  intro x m hm hx
  have hmleft : 3 ≤ m := (le_max_left 3 m₀).trans hm
  have hmright : m₀ ≤ m := (le_max_right 3 m₀).trans hm
  obtain ⟨t, ht, hroot, _hgap₀, _hgap⟩ := exists_discrete_root_eq_approx
    hp₀ hp₁ hlam hlamroot (by omega : 2 ≤ m + 1)
  have hL := hleft hmleft ht hroot hlam hlamroot hx
  have hR := hright hmright hx
  have hLoose : (switchedCouplingMeasure p m).real {z |
      switchedRescaledAbsorption p lam m z.2 < ((-x : ℝ) : WithTop ℝ)} ≤
      C * Real.exp (-θ * x) := by
    apply (measureReal_mono ?_).trans hL
    intro z hz
    change switchedRescaledAbsorption p lam m z.2 < ((-x : ℝ) : WithTop ℝ) at hz
    change switchedRescaledAbsorption p lam m z.2 ≤ ((-x : ℝ) : WithTop ℝ)
    exact le_of_lt hz
  calc
    (switchedCouplingMeasure p m).real {z |
        switchedRescaledAbsorption p lam m z.2 < ((-x : ℝ) : WithTop ℝ) ∨
          (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2} ≤
        (switchedCouplingMeasure p m).real {z |
          switchedRescaledAbsorption p lam m z.2 < ((-x : ℝ) : WithTop ℝ)} +
        (switchedCouplingMeasure p m).real {z |
          (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2} := by
      change (switchedCouplingMeasure p m).real
        ({z | switchedRescaledAbsorption p lam m z.2 < ((-x : ℝ) : WithTop ℝ)} ∪
          {z | (x : WithTop ℝ) < switchedRescaledAbsorption p lam m z.2}) ≤ _
      exact measureReal_union_le _ _
    _ ≤ C * Real.exp (-θ * x) + D * Real.exp (-θ * x) :=
      add_le_add hLoose hR
    _ = (C + D) * Real.exp (-θ * x) := by ring

end Berw
