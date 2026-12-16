# BERW main-theorem campaign — current verified state

## Completed source result IDs and audit

The clean root DAG has **686 axiom records over 685 distinct declarations**, all depending only on `propext`, `Classical.choice`, and `Quot.sound`. The full `check.sh` run passed with no forbidden proof placeholders or project axioms, and `External.lean` remains empty.

The complete source IDs are:

```text
R5, R7, R8, R9, R10, R13, R14, R15,
R17, R21, R22, R23, R25, R26, R27
```

The partial IDs are:

```text
R2, R3, R4, R6, R11, R12, R16, R18, R19, R20, R24
```

R1 alone remains wholly unformalized. No main Theorem A/B/C package is complete, and the Siege goal #1 remains OPEN.

## New verified main-theorem components

- **Deterministic Theorem B (`eq:pgf`):** `exists_deterministic_TheoremB` proves the uniform Poisson–geometric estimate for the actual expectation of `y^K_n z^A_n` on canonical BERW paths. It specializes full R10 to all initial active labels, replaces inactive-label deadlines by non-reappearance, proves Fubini from measurability of the finite-coordinate integrand, and applies the exact exponent mean/variance with the `Var/2` Taylor estimate. The two displayed explicit coefficients give the source's `a^{-c}+log(a)/m` error shape. Poisson/geometric convergence and the universal Gumbel corollary remain open, so R3 is partial.
- **R17 complete:** `R17Switched.lean` constructs a genuine full-history/fresh-choice switched measure, proves its preparation marginal is `fullMeasure`, includes both initial occupancy and all later births, and proves convergence in probability of normalized total activity to `fullLimit/(1-p²)`. Together with the actual deterministic-window moment block, this discharges Proposition 5.2 without an asymptotic premise.
- **R18 switched left-tail block:** `SwitchedWindow.lean` constructs the actual full-history/fresh-window coupling and proves second-half weight domination, exact `L_m`/absorption/R9 event identification, product-measure averaging, and a finite uniform left-tail estimate. The final `u=e^x/M^p` substitution/asymptotic simplification, right tail, and packaged two-sided exponential estimate remain open.

## Other proved components that must not be overstated

- Theorem C: actual selected-threshold Laplace/death identities, `+∞` handling, canonical paths, deterministic unique last label, highest-point topology/target law and Step-2 compactness/count/approximation estimates. Stochastic R10 averaging, count tightness, vague/PPP convergence and limiting highest-point transfer remain open.
- R19: Gamma cumulants and the analytic eventual-tail-to-MGF/UI implication. Actual R18 and the final probabilistic assembly remain open.
- R12/R16: exact mixed-Gumbel/Cox transforms and normalized positional/count-law components. Actual switched absorption approximation and spatial/triple convergence remain open.
- R24: deterministic opposite-end weights and the universal time-rate transfer remain conditional on the actual universal Gumbel limit now approachable from `eq:pgf`.

## Next exact targets

1. Derive R3's actual Poisson/geometric and universal Gumbel consequences from `exists_deterministic_TheoremB`, then discharge R24's universal premise and R12's zero-family bridge.
2. Finish R18's left-tail asymptotic and independent right-tail assembly, then combine both into the source's two-sided bound on the actual switched law.
3. Feed full R10 into actual selected-threshold averaging and prove Theorem C's stochastic count tightness, staircase approximation, vague PPP convergence and highest-point/last-label law.
4. Prove R16's spatial Cox/joint law and assemble Theorem A from R11/R17/R18/R19/R23 on the actual process.
