# R9 / `eq:global`: fidelity and verification

## Result

`GlobalAbsorption.lean` proves both bounds in equation `eq:global` of
`BERW_absorption.tex` for the actual finite labelled BERW PMF trajectory:

- `Berw.R9_absorption_bound`: for every natural `n`, the probability mass of
  `{ξ | occupancy ξ = 0}` at time `n` is at most
  `exp (-(R9LowerConst p * windowWeight p lam η * r^n))`.
- `Berw.R9_survival_bound`: for `m + 1 ≤ n`, the mass of
  `{ξ | 0 < occupancy ξ}` is at most
  `DupperUpperConst p * windowWeight p lam η * r^n`.

The presentation uses memory length `M = m + 1`; hence the manuscript's
`m ≥ 2` is `1 ≤ m` in the survival theorem. The birth probability is exactly
`p / M`, with no free kernel parameter in either final theorem. Here
`r = exp (-t/M)`, `t` is the discrete tilt root and `lam` is the continuous
root, exactly as in the source. The roots are arguments with their defining
equations, not additional probabilistic assumptions.

`windowWeight p lam η` sums `weight p lam ((j+1)/M)` over occupied physical
slots, so it is precisely the source's `V` for an initially labelled binary
window. The formulation allows arbitrary inherited labels, which only
strengthens the statement. The terminal events are the source's `T ≤ n` and
`T > n`, respectively: the first is the event `A_n = 0`, and the second is
`A_n > 0`.

The explicit constants depend only on `p`:

- `R9LowerConst p = (1-p) * DupperLowerConst p`, and
  `DupperLowerConst p = exp (2/p)^(-1)`;
- the upper constant is `DupperUpperConst p` from the integrated `Dupper` proof.

## Actual proof inputs

No R10, multi-time comparison, independence of the BERW families or packaged
product approximation is assumed. The proof uses:

1. `trajectory_pgf_comparison` at `z=0`, from the actual BERW update kernel;
2. `Phi_at_zero`, identifying each independent-family empty probability;
3. `tiltedRenewal_lower_bound` and `D_lower_of_tilted_lower`;
4. `Dupper_explicit` for the survival/mean bound;
5. `trajectory_mean` and an indicator/Markov inequality on the actual PMF law.

The new lemma `Dlower_of_lifetime_le_time` proves the lower `Dupper` estimate
under `j ≤ n`, not just `M ≤ n`. This is exactly the early-time condition in
the manuscript's R9 proof. If `n < j`, `Phi_zero_of_time_lt_lifetime` proves
that the independent-family empty-family factor is zero. These two cases give
`Phi_n(j,0) ≤ exp (-c w(j/M) r^n)` for every `n`. Taking finite products gives
the independent-product bound, and the actual comparison transfers it to the
absorption probability.

For survival, `remainingMean_le_R9` sums the upper `Dupper` bound over all
physical initial entries. `trajectory_mean` identifies that sum with the
actual expected occupancy, and `survival_real_le_integral_occupancy` bounds
the survival probability by this expectation.

## Verification

From `.ultramath/smxq0kvjc/m4`, with `ROOT` equal to the integrated Lean
source directory, the clean build and audit were run as:

```bash
rm -f .build/GlobalAbsorption.olean .build/AuditGlobalAbsorption.olean
export LEAN_PATH="$ROOT/.build:$LEAN_PATH"
flock /workspace/nucleus/work/projects/default/repo/.scratch/berw-abc/lean.lock \
  -c 'nice -n 5 lean -o .build/GlobalAbsorption.olean GlobalAbsorption.lean'
export LEAN_PATH=".build:$LEAN_PATH"
flock /workspace/nucleus/work/projects/default/repo/.scratch/berw-abc/lean.lock \
  -c 'nice -n 5 lean -o .build/AuditGlobalAbsorption.olean AuditGlobalAbsorption.lean'
```

Logs are `.build/clean-build.log` and `.build/axioms.log`. The final clean
build exited 0 (only two linter suggestions about `simpa`). The axiom audit
covered both final theorems and eight principal supporting declarations. All
ten entries are exactly:

```text
[propext, Classical.choice, Quot.sound]
```

There are no project/custom axioms. A token scan of `GlobalAbsorption.lean`
for `sorry`, `admit`, `native_decide` and `axiom` passed. The source SHA-256
at audit was
`4a1b3909ee5110a2a32ea3d259ecd441d4e17aa0d9b85ee83108041bd88a9cd6`.

## Scope

This completes R9. It does not prove R10/`eq:product`, the deterministic
Poisson-geometric Theorem B, or Theorems A/C. No shared root file was edited;
integration into the common DAG is intentionally left to the coordinator.
