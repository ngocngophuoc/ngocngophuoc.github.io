# Observation-time BERW comparison and R6

## Outcome

This submission proves the common-time observation-PGF comparison for the
actual finite BERW trajectory and, from it, the manuscript's full subcritical
second-moment estimate (3.7).  The main final declaration is

```lean
Berw.trajectory_second_moment_subcritical
```

For a memory of length `m+1`, a deterministic labelled initial window `η`,
`0 < p < 1`, and `b = p/(m+1)`, it states

```text
E_η[A_N^2] ≤ f_N^2 + (2 * (1-p)⁻¹ - 1) * f_N,
f_N = E_η[A_N],    A_N = occupancy(η_N).
```

This is an actual `Berw.trajectory` statement, not an arbitrary probability
space or an abstract bridge.  The PGF comparison and the mean are proved, not
hypotheses.  No result about Theorem A, B, or C is claimed.

## Files

- `ObservationPGF.lean`: physical-slot PGF products, exact `advance` and
  `choice` recursions, and common-time trajectory comparison.
- `PGFMoments.lean`: finite-PMF polynomial PGFs and exact first/second moment
  identities.
- `TrajectoryMean.lean`: the actual BERW mean recursion and trajectory mean.
- `TrajectorySecondMoment.lean`: exact denominator clearing and the R6 second
  moment bounds.
- `AuditObservation.lean`: axiom audit of ten central declarations.
- `check.sh`: clean private build and audit.
- `logs/build.log`, `logs/audit.log`: logs of the passing run.

## Source-fidelity table

| Manuscript statement | Lean result | Status and exact scope |
|---|---|---|
| R5 / (3.5), common time `n_i=N`, all initial labels, common argument `z` | `trajectory_pgf_comparison` | **Complete for this case.** Proves both `0 ≤ ∏Φ - E[z^A_N]` and the upper bound by the sum of exact expected quadratic newborn weights. The index is zero-based internally, so slot `j` has remaining lifetime `j+1`; a newborn has lifetime `m+1`. This preserves selection before removal. |
| R5 exact conditional products | `remainingProduct_advance`, `remainingProduct_succ`, `integral_remainingProduct_step`, `remainingProduct_conditional_bounds` | **Complete for the common-time interpolation.** Deletion, shifting, one possible copy, the reciprocal birth denominators, and `E[F_next|history]=Q(1-U)` are all evaluated on the actual finite `choice` PMF. |
| R5 for arbitrary `n_i`, `z_i`, and `J` | none | **Not proved.** No multivariate/different-observation-time claim is hidden in `trajectory_pgf_comparison`. |
| (3.6), first identity `f_N=Σ_i D_N(i)` | `trajectory_mean` | **Complete for every deterministic initial labelled window.** Internally the sum is over active physical slots with lifetimes `j+1`. |
| Polynomial PGF moments | `moments_countingPGF_one` | **Complete.** For the actual trajectory PGF, `Q(1)=1`, `Q'(1)=E A_N`, and `Q''(1)+Q'(1)=E[A_N^2]`. |
| R6 / (3.7) | `trajectory_second_moment_subcritical` | **Complete.** Uses the actual `trajectory` with source `b=p/(m+1)`, strict `0<p<1`, and `B_∞=(1-p)⁻¹`. No R8--R10 or renewal estimate is used. |
| R6 with any verified bound `B_N-1 ≤ C` | `trajectory_second_moment_bound`, `trajectory_second_moment_expectation_bound` | **Complete explicit bridge and theorem.** The numerical upper bound `C` is discharged explicitly; no probabilistic hypothesis is packaged as an assumption. |

The independent comparison family is geometric, so its exact PGF `Phi` is
rational.  It would be incorrect to insert `Phi` directly into the existing
polynomial-only R6 helper.  `familyNumerator` and `familyDenominator` clear
the common affine denominator exactly.  The polynomial comparison is then
applied to `Q * familyDenominator^occupancy` and `remainingNumerator`.
There is no truncation or approximate replacement of the independent family.

## Proof structure

1. A slot with index `j` has `j+1` opportunities to copy.  The oldest parent has
   reduced factor `Phi_n(0,z)=1`; a copied one contributes
   `Phi_n(m+1,z)` at the newest slot.
2. The actual `choice` probabilities give the exact next-product mean
   `reducedProduct * (1 - occupancy * newbornWeight)`.
3. `comparison_product_bounds` supplies the quadratic one-step error.  Finite
   PMF total expectation and telescoping prove the common-time comparison.
4. A parallel exact recursion gives `f_N = Σ active D_N(j+1)`, so the actual and
   independent PGFs have equal values and first derivatives at one.
5. Denominator clearing turns the rational comparison into an exact polynomial
   comparison.  The numerator second-factorial sum expands as
   `Σ (D_i-(B_N-1))^2 = ΣD_i^2 - 2(B_N-1)f_N + k(B_N-1)^2`.
   After cancellation and discarding `ΣD_i^2 ≥ 0`, the bound
   `B_N ≤ (1-p)⁻¹` gives source (3.7).

## Reproduction and audit

From `.ultramath/smxpyr32y/m3/` run

```bash
./check.sh
```

The script deletes only this member's private `.build`, then invokes Lean
4.33.1 serially under the requested `flock` for all four modules and the audit.
It reads the integrated library from the existing shared `.build` and writes no
shared source or build file.  The last clean run passed with only deprecation
and linter warnings; see `logs/build.log`.

`logs/audit.log` records the same axiom list for each of the ten audited central
results:

```text
[propext, Classical.choice, Quot.sound]
```

The forbidden-token scan in `check.sh` also passed.  There are no `sorry`,
`admit`, `native_decide`, or project axioms.

## Exact remaining gaps

- Full multi-time, familywise joint PGF comparison for distinct `n_i`, `z_i`,
  and a selected subset `J` remains open.  Only its common-time total-population
  case is established here.
- No uniform estimate of the summed expected `U_s^2` is claimed.  Thus R8--R10,
  random-window mixing, and Theorem B assembly remain untouched.
- R7, Theorem A, and Theorem C are not addressed by this submission.
