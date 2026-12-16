# Actual filtered BERW activity (R17 moment block)

## Result

`ActualActivity.lean` constructs the genuine BERW process and proves the mean/variance part of manuscript Proposition `prop:activity` for every deterministic finite labelled initial window and every `0 < p < 1`.

The final theorem is **`Berw.actual_activity_mean_variance`**. Its only mathematical parameters/hypotheses are the finite label type, the initial window, and `hp0 : 0 < p`, `hp1 : p < 1`. It concludes, on the constructed probability space:

- `N = infiniteBirths (pathBirth η ·)` belongs to `L²`;
- `E N = p * remainingWeight (binaryWindow η) / ((m+1)(1-p))`;
- `Var N ≤ E N / (1-p)^2`;
- the actual centered Bernoulli partial sums converge in `L²` to `(1-p)(N-E N)`.

There are no hypotheses `hAsum`, `hcond`, `hstep`, adaptedness, absorption, or optional stopping in this final statement. `binaryWindow` merely forgets labels. With `BinaryWindow m` of length `m+1`, its initial remaining weight is exactly the source's `∑_{i∈I} i`; hence the displayed mean is the source's `p/(m(1-p)) ∑ i` after the established indexing shift.

## Actual mathematical construction

1. `pathWindow η c` uses the actual `advance` update. Choice coordinate zero is dummy, and `c(s+1)` produces the update from time `s` to `s+1`. Thus `Filtration.piLE s` is precisely the pre-birth filtration.
2. `berwChoiceKernel` applies the existing physical-slot `choice` law to the window determined by the finite history. `choiceTrajectoryMeasure` is the genuine Ionescu–Tulcea measure (`Kernel.traj`) for these kernels, not a new abstract bridge or independent-sequence model.
3. `condExp_pathNext_test` proves for every finite-window real test `F`:
   `E[F(η_s,c_{s+1}) | F_s] = ∫ F(η_s,a) d choice(η_s)(a)`.
   The proof uses `Kernel.condExp_traj`, `integral_traj`, and `map_traj_succ_self`; inherited labels are retained by `advance`.
4. `integral_pathWindow_test` is an arbitrary-test induction using that conditional identity and `integral_step`. Consequently every process marginal is exactly the integrated finite PMF `trajectory`. `integral_occupancy_pathWindow` then identifies its mean with `remainingMean` via `trajectory_mean`.
5. `sum_remainingMean_range_le_subcritical` applies `sum_D_range_le_lifetime` to each occupied position. This uniformly bounds partial sums by `∑_{occupied j}(j+1)(1-p)⁻¹`. Therefore `summable_remainingMean_subcritical`, and then `summable_expected_occupancy_choiceTrajectory`, discharge the former `hAsum` gap with no second-moment substitution.
6. `binaryWindow_advance` proves label forgetting commutes with the real selection-before-removal update; `countOnes_binaryWindow` identifies binary activity with labelled occupancy. `condExp_pathBirth` specializes the conditional kernel identity using `integral_copiedOne`, proving the Bernoulli mean `(p/(m+1)) A_s`.
7. Bounded finite-window tests provide all `MemLp` inputs, finite-history factorization provides adaptedness, and `activity_mean_variance_of_summable` supplies the already verified infinite martingale argument.

## Reproduction and audit

From `.ultramath/smxq0kvjc/m6`:

```bash
./check.sh
```

The script removes only the private `.build`, sets `LEAN_PATH` to the private and integrated Berw builds, and serializes each Lean invocation with

```bash
flock /workspace/nucleus/work/projects/default/repo/.scratch/berw-abc/lean.lock -c 'nice -n 5 ...'
```

Evidence:

- `.build/ActualActivity.log`: clean successful module build (no diagnostics);
- `.build/AuditActual.log`: all 13 `#print axioms` records, including the final theorem;
- `.scratch/final-check.log`: captured complete run;
- `AuditActual.lean`: audited declaration list;
- `check.sh`: exact build and token-scan commands.

The final audit result is that every audited declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`. The scan of `ActualActivity.lean` and `AuditActual.lean` found no `sorry`, `admit`, `native_decide`, or `axiom` token.

Integrated inputs used as proofs (not as new axioms): `Window`, `ObservationPGF`, `TrajectoryMean`, `TrajectorySecondMoment`, `R8Activity`, `InfiniteActivity`, and `ActivityLimit`, plus Mathlib's Ionescu–Tulcea and conditional-expectation libraries.

## Exact remaining gaps

This completes the deterministic-window filtered-process and expected-activity prerequisites listed for R17, and assembles its exact mean/variance and centered-series conclusions. It does **not** claim the later assertion `S_∞^(m)/m^p → Z_p/(1-p²)` in `prop:activity`; that still requires the actual full-history profile/R23 and random-initialization normalization argument. It does not claim Theorem A, B, C, R7/Dsharp, or the multivariate R5 work. No such missing statement has been packaged as a hypothesis.
