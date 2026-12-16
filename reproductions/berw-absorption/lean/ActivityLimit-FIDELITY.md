# Phase 2 result: infinite activity and R17 moments

## Outcome

This submission closes the substantive infinite-horizon part of Proposition 5.2 (R17) for the checked `Berw.BinaryWindow` dynamics. It proves the infinite activity/birth identity, constructs the L2 limit of the centered Bernoulli martingale differences, identifies that limit with `(1-p)*(N-E N)`, and derives the exact mean and variance formulas of R17. It does **not** claim Theorem A, B, or C, nor the final probability limit in R17.

No absorption, optional-stopping, R7, R10, or R23 assertion is assumed. The predecessor not supplied by this module (but internal to the manuscript, not an external literature result) is summability of expected activity. It is retained explicitly as `hAsum` and is expected to come from R6 when the actual BERW process is instantiated.

## Reproduction and logs

From this directory:

```bash
cd /workspace/nucleus/work/projects/default/repo/.ultramath/smxpyr32y/m1
bash check.sh 2>&1 | tee build.log
```

The script removes only the private `.build`, rebuilds the two proof modules serially with Lean 4.33.1 under the campaign lock, audits the declarations, and scans the two proof files for forbidden tokens. The supplied integrated Berw `.olean` files are a prerequisite; no shared source is edited.

- Full console log: `build.log`
- Final module log: `.build/ActivityLimit.log`
- Axiom audit: `.build/AuditActivity.log`
- Final result: build and scan pass. All 11 audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- The two remaining messages are style-linter warnings (`<;>` versus `;`), not Lean errors.

## Main declarations

### `InfiniteActivity.lean`

- `exists_l2_sum_martingale_differences`: for adapted conditionally centered L2 increments with summable variances, produces an L2 limit `M` of the actual partial sums, proves `E M = 0`, and proves exactly
  `Var M = tsum (fun s => Var (d s))`.
- `exists_l2_sum_bernoulli_sub`: specializes to Bernoulli increments `X_s-Q_s`; summability of `E Q_s` yields L2 convergence and `Var M <= tsum_s E Q_s`.
- `exists_l2_sum_bernoulli_sub_const_mul`: specializes to `Q_s=b*A_s`, yielding `Var M <= b*tsum_s E A_s`.

The L2 argument constructs an orthogonal family in the Hilbert space `Lp ℝ 2 μ`. Summable squared norms give summability of the L2 increments. L2 convergence implies L1 convergence on a probability space, giving the limiting mean; continuity of the L2 norm gives the limiting second moment.

### `ActivityLimit.lean`

- `ae_summable_and_integral_tsum_of_nonneg`: from summable expected nonnegative terms, obtains almost-sure summability and the integral/tsum interchange.
- `summable_births_and_remainingWeight_tendsto_zero`: derives summable births and vanishing remaining weight from summable path activity and the exact window update.
- `infiniteActivity_eq_of_summable`: proves the infinite path identity
  `infiniteActivity eta = R0 + (m+1)*infiniteBirths birth`.
- `tendsto_centered_births_sum_of_summable`: proves the infinite centered-birth limit for every such path.
- **`activity_mean_variance_of_summable`** (main theorem): for a filtered stochastic `BinaryWindow` path with exact one-step dynamics, a deterministic initial window, and conditional birth mean `(p/(m+1))*A_s`, proves
  1. `N` is in L2;
  2. `E N = p*R0 / ((m+1)*(1-p))`;
  3. `Var N <= E N / (1-p)^2`;
  4. the centered birth partial sums converge in L2 to `(1-p)*(N-E N)`.

Here `N ω = infiniteBirths (birth ω) = tsum_s (birth ω s).toNat` as a real random series. Almost surely the activity series is summable, so this `tsum` is the ordinary finite total number of births on the paths relevant to the conclusion.

## Source-fidelity table

The source window has length `m`, whereas Lean's `BinaryWindow m` has `m+1` slots. With this established indexing convention:

| Manuscript R17 item | Formal statement | Status and fidelity |
|---|---|---|
| Each initial one at position `i` contributes `i`; every later one contributes `m` | `remainingWeight` and `activity_eq_initialWeight_sub_final_real`; infinite version `infiniteActivity_eq_of_summable` | Complete. `remainingWeight eta0` is the position-weighted initial sum; later births have weight `m+1`. |
| `J_{s+1}-b*A_s` with `b=p/m` | `X_s - fun ω => (p/(m+1))*A_s` | Exact after the length shift. The Bernoulli property is proved from `Bool.toNat`, not assumed. |
| The martingale sum converges in L2 | `exists_l2_sum_bernoulli_sub_const_mul` | Complete for the general filtered process, using only summable expected activity and the stated conditional means. |
| The sum equals `(1-p)*(N-E N)` | Fourth conclusion of `activity_mean_variance_of_summable` | Complete. An a.e.-convergent subsequence identifies the abstract L2 limit with the deterministic pathwise limit. |
| `E N = p/(m*(1-p)) * sum_i i` | Second conclusion: `E N = p*R0 / ((m+1)*(1-p))` | Exact, with `R0` the corresponding weight sum. |
| `Var N <= E N/(1-p)^2` | Third conclusion | Exact. The proof also proves `b*tsum_s E A_s = E N` using the infinite activity identity. |
| `S_infinity^(m)/m^p -> Z_p/(1-p^2)` in probability | Not stated | Remaining: requires the random full-history profile limit R23 and the final normalization/Chebyshev argument. |

The theorem assumes only `p < 1`; hence it includes the source range `0 < p < 1` without imposing additional parameter restrictions.

## Proof of the pathwise passage (key checked estimate)

For finite birth and activity partial sums `B_n`, `A_{<n}`, and residual weight `R_n`, the existing exact identity gives

`(m+1)*B_n = A_{<n} + R_n - R_0`.

Together with the newly proved `R_n <= (m+1)*A_n`, nonnegativity, and summable activity, this yields

`(m+1)*B_n <= (m+2)*infiniteActivity`.

Thus births are summable. Since activity terms tend to zero and `R_n <= (m+1)*A_n`, `R_n` tends to zero. Taking limits in the exact finite identities gives the infinite activity and centered-birth formulas. There is no finite-to-infinite stopping assertion hidden in this argument.

## Exact remaining gaps

1. **Actual BERW process instantiation.** `Berw.Window` supplies finite labelled PMF transitions, while this theorem uses an already constructed filtered stochastic trajectory. One must construct/lift the full trajectory and filtration, identify `countOnes` with the labelled occupancy (forgetting labels), and verify the conditional-mean and measurability premises from `Window.integral_copiedOne`.
2. **R6 expected-activity input.** `hAsum` is not proved here. It must be derived for the actual window histories from the full observation-time/family first-moment development. No second-moment or mixing assertion is used as a substitute.
3. **R17's final probability limit.** The proposition's assertion `S_infinity^(m)/m^p -> Z_p/(1-p^2)` is not proved. It still needs R23's empirical-profile limit and the random-initialization argument.
4. **Theorem A assembly.** R18 tails, R19 mgf/moment differentiation, R20, and Theorem A assembly remain outside this submission. No R23 or later result has been introduced as an axiom.

## Files

- `InfiniteActivity.lean`: general infinite martingale-series and Bernoulli theorems.
- `ActivityLimit.lean`: nonnegative random series, deterministic infinite window identities, and the main R17 moment theorem.
- `AuditActivity.lean`: exact `#print axioms` audit covering all substantial declarations.
- `check.sh`: clean serial reproduction.
- `build.log`, `.build/InfiniteActivity.log`, `.build/ActivityLimit.log`, `.build/AuditActivity.log`: build and audit evidence.
