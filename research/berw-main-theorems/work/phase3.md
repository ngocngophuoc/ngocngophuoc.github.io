# BERW main-theorem campaign — current verified state

## Completed source result IDs and audit

The clean 111-module DAG has **938 axiom records over 937 distinct declarations**, all depending only on `propext`, `Classical.choice`, and `Quot.sound`. The full `check.sh` run passed with no forbidden placeholders or project axioms; `External.lean` remains empty.

Complete IDs:

```text
R5, R7, R8, R9, R10, R13, R14, R15,
R17, R18, R21, R22, R23, R25, R26, R27
```

Partial IDs:

```text
R2, R3, R4, R6, R11, R12, R16, R19, R20, R24
```

R1 alone remains wholly unformalized. No main Theorem A/B/C package is complete, and goal #1 remains OPEN.

## New verified components

- **Global marked PPP:** `theoremCGlobalPointProcess` is one genuine sigma-finite law on Giry counting measures. It has compact-support Laplace, bounded-below voids and a.s. finiteness, top-null, and integer projective restrictions with exact `theoremCIntensityAbove` intensities. This is target construction, not a BERW limit.
- **Genuine projective-vague tightness:** `isTightMeasureSet_disappearanceVagueCoordinates` proves all-m tightness of actual BERW laws in cemetery-free one-point compactification coordinates. Compact boxes, a single all-height exceptional event, compact-supported test evaluations and exhaustion are included. A raw-measure homeomorphism and actual vague convergence remain unproved.
- **Compact/finite-tail and convergence infrastructure:** `tendsto_selectedThreshold_markedLaplace` and its joint form prove actual finite-tail transforms; `TheoremCFiniteStaircase` gives signed staircase and joint Laplace tools; `CompactMoments` supplies compact-cube moment convergence. `TheoremCVagueAssembly` supplies a genuine tight separating-Laplace criterion on Polish/Borel spaces, plus actual extinction/Giry measurability, not full vague convergence.
- **Global R16 Cox construction:** `r16GlobalCoxKernel` uses one shared full-history `coxCountRate` in every finite component and mixes by `fullMeasure`. Exact finite/compact-region voids, positive-rate whole vacancy zero, top-null and the normalized/unnormalized profile identity are proved. Compact Laplace/projective uniqueness/local-finiteness and transport convergence remain separate.
- **R16 transport layer:** exact selected-window/profile identities, AE profile/mass cutoffs, AE vague-coordinate tightness, joint finite-tail transforms, common-root packaging, conditional disappearance-to-Cox transport and conditional highest/triple transfer are proved. Their `hC` input—the arbitrary compact-test/full-vague limit—is still explicit and open.
- **Compatibility:** all standalone transport imports have proper `Berw.` prefixes. `measurable_familyDeath_compactLimit`, `measurable_rescaledDeathTime_compactLimit`, `measurable_familyDeath_giry` and `r16TransportWindowMeasurableSpace` resolve cross-module name collisions without changing proof statements. No siblings or existing accepted APIs are conflated.

## d4 remains explicitly open

The Phase-8 direction for arbitrary compact-support nonnegative tests ended without a solution. The abandoned `TheoremCCompactLimit.lean` still has errors in height-intensity evaluation (including `Measure.restrict_withDensity` and two unsolved integral goals). It is not imported as a completed convergence theorem. The separate `CompactMoments.lean` is valid. The older finite-tail/joint-limit compatibility module used by R16 transport is included at its proved scope.

The remaining work is to repair exact upper-height/intensity identities, finish arbitrary discontinuous-staircase/complement/tight-count assembly, identify the final vague state and global target, and only then claim Theorem C vague convergence and R16 spatial convergence.

## Next exact targets

1. Complete d4's arbitrary compact-support limit and pass it to genuine vague weak convergence on the actual disappearance configurations, then transfer to the highest point/last label.
2. Discharge R16's `hC` (conditional on full histories) and derive its spatial/triple limit without treating the newly built target law as convergence.
3. Convert fixed-window PGF limits into Poisson/compound-Poisson law convergence and connect the general-a CDF input to random histories for R12 and a real-valued limit for R24.
4. Use completed R17/R18 and actual weak-limit inputs for R19 and Theorem A's polynomial moments, mean and variance.

Earlier complete foundation remains in force: deterministic B `eq:pgf`, fixed-window actual PGF limits and universal Gumbel CDF; R17 switched activity; and the full two-sided R18 switched tail.
