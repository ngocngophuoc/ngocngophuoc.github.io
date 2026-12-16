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
