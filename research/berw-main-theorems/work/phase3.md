# BERW main-theorem campaign — current verified state

## Completed source result IDs and audit

The clean 125-module DAG has **1.021 axiom records over 1.020 distinct declarations**, all depending only on `propext`, `Classical.choice`, and `Quot.sound`. The full `check.sh` run passed with no forbidden placeholders or project axioms; `External.lean` remains comment-only.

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
- **Exact Phase-8.1 tail identities and transforms:** `TheoremCHeightIntegral` discharges the former upper-height/full-intensity evaluation gap; `TheoremCPeriodicTails` proves strict-tail decompositions and count perturbations; `TheoremCCompactTailPPP`/`TheoremCActualGlobalLimit` prove actual joint finite-tail transforms to the genuine global PPP. Phase 8.2 assembles these into the arbitrary compact-support limit below.
- **Actual arbitrary compact-support limit (Phase 8.2):** `TheoremCCompactSupportLimit` proves `exists_tendsto_compactSupport_selectedThreshold_global` for every continuous nonnegative `g` with `HasCompactSupport g`, using the exact compact-topological BERW hypotheses, constructive unique positive root and only hV/hprofile convergence inputs. Positive/negative signed-tail components, full-measure target support and all-index source/target count tails complete the diagonal argument. It has no metric, target-law, moment or vague-convergence premise.
- **Interfaces from the other accepted Phase-8.2 components:** `TheoremCTargetTransform` supplies the explicit κ–height–position target formula; `ActualDisappearanceLaplaceMeasurable` proves all-m source well-definedness; `TopologicalStep2` proves fixed-level uniform approximation; and `TheoremCActualVectorGlobal` identifies the genuine restricted global PPP target for finite-tail vector TID. Only these five accepted modules are integrated; the metric-strengthened first m2 submission is excluded.
- **Actual finite-tail laws:** `TheoremCSequenceApprox` proves all-index actual tail-vector tightness, actual vector convergence in distribution from its explicit target-Laplace/profile premises, and a count-tail diagonal approximation. `R16ActualTailVectorLimit` proves selected finite-tail vector convergence and an AE switched-history version to the upper PPP target. These are genuine distributional finite-tail results, not full vague or Cox convergence.
- **Topology and target coordinates:** `TheoremCLaplaceTopology` proves tight Laplace-to-weak convergence without a Polish premise, retaining `T2Space`, `BorelSpace`, `HasOuterApproxClosed`, both tightness assumptions and separating additive tests. `TheoremCGlobalVague` constructs the target coordinate law and exact integer/compact-support transforms only; it never asserts actual source-to-target convergence.
- **One-atom stability:** `HighestSingleAtom` proves label-preserving eventual singleton stabilization under Dirac restriction limits and the induced finite-height highest-pair statement. It is not a general nondegenerate vague-to-highest proof.

## Arbitrary compact-support limit proved; vague assembly remains open

The old abandoned Phase-8 `TheoremCCompactLimit.lean` remains excluded. The Phase-8.2 result is a new accepted self-contained module built on the separately proved height identities, finite-tail transforms and count-tail infrastructure. It proves the single-test arbitrary nonnegative compact-support Laplace limit, not a general vague law or all of Theorem C.

The remaining work is to identify or instantiate the final vague-state structure, represent compact tests by a separating projective family, prove actual source-to-target vague convergence and transfer it to a nondegenerate highest/last-label limit. The conditional R16 `hC`/Cox/triple assembly remains explicit and open despite the unconditional single-test limit.

## Next exact targets

1. Use `exists_tendsto_compactSupport_selectedThreshold_global` together with projective-vague tightness and the correct target coordinates to establish actual vague convergence, then handle nondegenerate highest-point stability.
2. Instantiate R16's `hC` (conditional on full histories) from the new compact-support limit where its exact parameter/profile interfaces permit, and derive the spatial/triple limit without assembling an unconditional result as the conditional one.
3. Convert fixed-window PGF limits into Poisson/compound-Poisson law convergence and connect the general-a CDF input to random histories for R12 and a real-valued limit for R24.
4. Use completed R17/R18 and actual weak-limit inputs for R19 and Theorem A's polynomial moments, mean and variance.

Earlier complete foundation remains in force: deterministic B `eq:pgf`, fixed-window actual PGF limits and universal Gumbel CDF; R17 switched activity; and the full two-sided R18 switched tail.
