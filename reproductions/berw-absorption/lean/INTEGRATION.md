# Integration log — Ultramath `smxpx7b5w`

All eight accepted submissions were independently read by the coordinator and rebuilt before acceptance. The integrated root module is `Berw.lean`; `./check.sh` performs a clean build. Final integrated result: **159 axiom records over 158 distinct declaration names**, all depending only on `propext`, `Classical.choice`, and `Quot.sound`; no forbidden placeholders or project axioms.

## Namespace and dependency adjustments

- `FamilyMoments.lean` now imports `Berw.Bounded`. Its probability-specific bound is `B_le_inv_one_sub_prob`; `tendsto_B_subcritical` delegates to `tendsto_B_prob_inv_one_sub`. `B_monotone_nat` handles the degenerate `m=0` case through `B_rec`.
- `Renewal.lean` also reuses the accepted generic bound. `B_le_succ_of_nonneg` is the distinct successor helper used by `RenewalMass.lean`. `tendsto_B` separately handles `m=0` and positive `m`.
- `Activity.lean` renames the elementary binary-window API to `BinaryWindow`, `shiftWindow`, and `countOnes`. This avoids clashes with `Berw.Window`, the labelled PMF kernel, and its `step`.
- `TheoremC.lean` is integrated as `Berw/Thresholds.lean`; its one inaccurate documentation heading was corrected from “Equation (5.2)” to `eq:select` without altering a theorem or proof.

Only these integration changes were made. Every changed name or compatibility wrapper was rebuilt in the common DAG, so no success was inferred solely from individual submissions' private builds.

## Status at the end of this swarm

The eight submissions established deterministic, finite-probability and analytic prerequisites. They did **not** finish Theorems A, B or C. In particular, the following remain unproved:

- full residual matrix-power identification and mixing, `eq:approx`, full R7/R8–R10;
- exact history-to-PGF instantiation of R5/R6 and assembly of Theorem B;
- Theorem C Steps 2–3, including Taylor specialization, vague/PPP convergence and last-label law;
- stopped/infinite activity, full R23, R16/R17 completion, R19–R20 and assembly of Theorem A.

`research/berw-main-theorems/work/phase2.md` lists those remaining targets. A status of *solved* on the completed swarm refers to its accepted prerequisite submissions, not to the main theorems.


## Phase 2 integration (accepted so far)

- `Approximations.lean` from `smxpyr32y/m7` completes R26 (the explicit form of `eq:approx`); 153 independent numerical inequalities were checked as an additional reproduction.
- `InfiniteActivity.lean` and `ActivityLimit.lean` from `smxpyr32y/m1` close the infinite-horizon R17 moment block under summable expected activity; the actual filtered BERW trajectory and that sum remain open.
- Import prefix `InfiniteActivity` was corrected to `Berw.InfiniteActivity` on integration.

The current integrated audit is **178 records / 177 distinct names**. The target A/B/C remains open, and later phase-2 submissions have not been counted here.


## Completion of phase 2 submissions

Added and independently reviewed `ObservationPGF`/`TrajectorySecondMoment`, `ResidualStep2Complete`, `Dupper`/`RenewalTail`/`PhiDenominator`, `TheoremCLaplace`, `RandomWindow`/`RandomWindowMixing`, and `R8Activity`.

Standalone imports were prefixed, the trajectory auxiliary `D_nonneg` was renamed `D_nonneg_of_mono`, and the minor root-bound helper in `Dupper` was renamed `lambda_le_two_div_of_root_simple` to avoid collisions with `Approximations`. The root DAG, including the standalone residual Step 2 bundle, was then rebuilt successfully.

Current measured audit: **279 records / 278 distinct declarations**. The eight phase-2 submissions are integrated, but A/B/C remain open. In particular, full `Dsharp`, multivariate R5 and R8–R10, PPP/vague/highest-point argument, exact filtered trajectory/profile convergence and Theorem A assembly have not been proved.


## Phase 3: actual global absorption

`GlobalAbsorption.lean` integrates `smxq0kvjc/m4` and gives the actual proof of R9 on the finite BERW `trajectory`, including the exact early-time `j≤n` treatment, without assuming R10. The integrated total is 289 axiom records over 288 names, after a clean whole-DAG rebuild. Dsharp and the principal theorems remain open.


## Phase 3: ionescu–Tulcea trajectory and activity moments

`ActualActivity.lean` lifts finite PMF updates into a genuinely filtered parent-choice process (`Kernel.traj`), proves exact conditional slot laws and arbitrary-test marginals, then derives summable expected activity from the deterministic lifetime budget. Its final R17 statement includes only the deterministic initial window and `0<p<1`; `hAsum` and conditional update hypotheses are discharged. The proposal also records the valuation that the normalized empirical profile limit remains open. The root DAG now has 302 axiom records over 301 distinct names.
