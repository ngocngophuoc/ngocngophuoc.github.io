# BERW main-theorem campaign — current verified state

## Completed source result IDs and audit

The clean root DAG has **781 axiom records over 780 distinct declarations**, all depending only on `propext`, `Classical.choice`, and `Quot.sound`. The full `check.sh` run passed with no forbidden proof placeholders or project axioms, and `External.lean` remains empty.

The complete source IDs are:

```text
R5, R7, R8, R9, R10, R13, R14, R15,
R17, R18, R21, R22, R23, R25, R26, R27
```

The partial IDs are:

```text
R2, R3, R4, R6, R11, R12, R16, R19, R20, R24
```

R1 alone remains wholly unformalized. No main Theorem A/B/C package is complete, and the Siege goal #1 remains OPEN.

## New verified main-theorem components

- **Deterministic Theorem B and corollaries:** `exists_deterministic_TheoremB` proves the uniform actual `y^K_n z^A_n` estimate. `exists_tendsto_fixedWindowPGF` and `exists_tendsto_fixedWindowFamilyPGF` derive the actual joint/family PGF limits and identify the Poisson PGF using `integral_poissonMeasure_pgf`. `exists_tendsto_universal_absorption_gumbel` proves finite-height convergence of actual shifted extended absorption CDFs to the genuine Gumbel law; `exists_scaled_absorption_mixedGumbel_error` supplies the general-a deterministic `hcdf` for R12. Pointwise PMF/weak-law conversion, compound-Poisson identification and stochastic R12 remain open, so R3 is partial.
- **R17 complete:** actual full-history/fresh-choice switched normalized activity, including both initial and later ones, converges in probability to `fullLimit/(1-p²)` without an asymptotic premise.
- **R18 complete:** `R18LeftAsymptotic.lean` proves the root-parametric left exponential tail with all cutoff and scale calculations. `SwitchedRightTail.lean` proves root-free/canonical right-tail versions using actual R9 survival and exact preparation first moments. The coordinator’s `R18Tail.lean` shares the canonical continuous root, constructs each finite root, and proves `exists_uniform_switched_absorption_twoSided_bound`: uniform `(C+D)e^{-θx}` control of the strict left/right event on the actual switched coupling, for all sufficiently large `m` and every `x≥0`, including `absorptionTime=top`.
- **Theorem C components:** `TheoremCSelectedAverage.lean` connects full two-set R10 to the actual disappearance-point Laplace functional with an exact selection Taylor error. `TheoremCTightness.lean` proves all-m stochastic tight counts and upper-rectangle real-mass bounds. `MarkedPPP.lean` constructs per-upper-height marked PPP laws with the true intensity, compact-support Laplace identities and rectangle/top void formulas. Global sigma-finite superposition, vague-topology/joint convergence and highest-point transfer remain open.
- **R16 spatial component:** `R16SpatialPPP.lean` constructs finite-total-intensity PPP/Cox laws on Giry counting measures with exact Laplace/void formulas, actual full-history mixing and the normalized profile Mittag–Leffler vacancy series. The full sigma-finite disappearance process and vague/triple convergence remain open.

## Other proved components that must not be overstated

- R19: Gamma cumulants and eventual-tail-to-MGF/UI implication. Actual R18 is now available; actual conditional/joint weak convergence and the polynomial-moment/mean-variance assembly remain open.
- R12/R24: deterministic general-a `hcdf` and universal Gumbel CDF limit are proved. Actual random-initial-history conditional probability assembly, R12 joint law and the real-valued `TendstoInDistribution` input used by endpoint time rates remain open.
- R24: deterministic opposite-end weights and conditional universal time-rate transfer are separate from that remaining law-conversion step.

## Next exact targets

1. Convert fixed-window Poisson/compound-Poisson PGF limits into the actual law convergence claimed by R3; connect the general-a CDF error to random initial histories for R12 and to a genuine real-valued law for R24.
2. Assemble Theorem C’s compact-test/staircase limit, vague-topology tightness and joint convergence, independently superpose lower-height PPP slabs, then transfer to the highest point/last label.
3. Extend finite spatial Cox constructions to the source’s full sigma-finite disappearance space and prove the actual conditional/triple law for R16.
4. Use completed R17/R18 and the actual weak-limit inputs to assemble R19 and Theorem A’s polynomial moments, mean and variance on the actual process.
