# BERW R5–R6 checked contribution (member m5)

## Files

- `FamilyMoments.lean`: mean recursion; monotonicity and the subcritical limit of `B`; finite and limiting total-mean identities; first and second derivatives of `Phi`.
- `PolynomialComparison.lean`: the one-sided second-derivative comparison for polynomial PGFs; finite-product first/second derivatives; the polynomial form of R6's raw second-moment bound.
- `ConditionalComparison.lean`: history-wise R5 product bounds, integration through `MeasureTheory.condExp`, and the final sum of one-step errors.
- `Audit.lean`: `#print axioms` for all 24 checked declarations.
- `verify.sh`: private clean rebuild under the shared Lean lock.
- `verification.log` and `.build/`: the successful clean-build log, per-module logs, and axiom output.

All source modules are in namespace `Berw` and import only Mathlib through the existing checked module `Berw.Comparison`. No project file outside this directory was changed.

## Exact verification

```bash
cd /workspace/nucleus/work/projects/default/repo/.ultramath/smxpx7b5w/m5
bash verify.sh > verification.log 2>&1
```

This command exited with status 0. It uses `LEAN_PATH=.build:/workspace/nucleus/work/projects/default/repo/reproductions/berw-absorption/lean/.build:$LEAN_PATH`, rebuilds the three modules serially under `.scratch/berw-abc/lean.lock`, and then elaborates `Audit.lean`.

Every audited theorem depends exactly on `[propext, Classical.choice, Quot.sound]`. The scan found no `sorry`, `admit`, `native_decide`, or `axiom` token. There are only tactic-linter warnings in `FamilyMoments.lean` and `PolynomialComparison.lean`.

## Mathematical and source fidelity

### Proved without an unexpanded limit premise

For `b >= 0`, `B_monotone_nat` proves monotonicity. For `b = p/m`, `m > 0`, and `0 < p < 1`, `B_le_inv_one_sub` gives the uniform bound and `tendsto_B_subcritical` obtains `B_n -> (1-p)⁻¹` by passing to the limit in the exact recurrence along `n+m`. `sum_D_range_add`, `tendsto_sum_D_subcritical`, and `tendsto_window_mean_subcritical` then prove R6's total-mean formula, for each lifetime and for every finite initial window.

`mean_eq_D_of_recursion` identifies `D_n(j)` as the unique solution of the exact mean birth/ageing recursion. `Phi_hasDerivAt_one` gives the mean `D_n(j)`, while `Phi_second_deriv_one` proves the independent family's second factorial moment `2(B_n-1)D_n(j)`.

### R5 comparison mechanism

`conditional_product_step_bounds` deduces the two history-wise inequalities from the exact finite product formula. `integral_conditional_step_bounds` integrates them with `integral_condExp`, including the `0 <= Q <= 1` reduction from the weighted error to `U²`. `expectation_comparison_of_conditional_steps` concludes

```
0 <= E(F 0) - E(F H) <= sum s in range H, E((U s)^2).
```

The statement uses actual sub-sigma-algebras and Bochner integrals. Integrability, conditional identities, and the bounds on `Q` are explicit.

### R6 second-moment comparison

The double-root factorization proof of `polynomial_second_deriv_le_of_eval_le` formalizes the assertion that ordered polynomial PGFs with equal value and first derivative at one have ordered second derivatives. The finite-product lemmas calculate all cross terms exactly. `R6_second_moment_bound_of_pgf_comparison` concludes `E[A(A-1)] + E[A] <= f² + (2C+1)f` in equivalent polynomial-derivative notation, assuming the independent one-family values `2*c*d_i`, `c <= C`, and `f >= 0`.

## Remaining gaps (not proved or claimed)

These modules do **not** construct the BERW labelled history, the sets `A_s`, or its finite-support probability mass functions/PGFs. Consequently they do not yet instantiate `F_0`, `F_H`, the observation horizons `n_i`, or the polynomial inputs `P i` and `Q` from the concrete branching process. That instantiation must discharge the displayed conditional/product and derivative hypotheses using the manuscript, rather than treating them as new axioms.

The untouched later work includes the `U_s²` estimates R8–R10 and Theorems A, B, C. No main theorem R1, R3, or R11 is asserted here, no external theorem is introduced, and no weaker result is being reported as a main result.
