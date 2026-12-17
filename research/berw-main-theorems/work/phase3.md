# BERW main-theorem campaign — current verified state

## Completed source result IDs and audit

The clean 136-module DAG has **1.102 axiom records over 1.101 distinct declarations**, all depending only on `propext`, `Classical.choice`, and `Quot.sound`. The full `check.sh` run passed with no forbidden placeholders or project axioms; `External.lean` remains comment-only.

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

## Compact-support limit and metric-host projective-vague convergence proved

The old abandoned Phase-8 `TheoremCCompactLimit.lean` remains excluded. Phase 8.2 established the single-test arbitrary nonnegative compact-support Laplace limit, not a general-β vague theorem or all of Theorem C. Phase 8.5 then supplied the real `ProbabilityMeasure.tendsto` theorem for actual projective-vague disappearance laws to `theoremCGlobalVagueLaw` on definitionally `Set.Icc (0:ℝ) 1`, in fixed-root and existential-root forms, with only hV/hprofile as stochastic convergence inputs.

`FiniteVagueTests` and `TheoremCVagueLawAssembly` turn every finite coordinate list into one nonnegative compact-support raw test and identify its actual/target map integrals. `GlobalTargetTightness` constructs exact target count boxes. `AlternativeLaplace` keeps cluster laws inside Prokhorov-tail boxes and identifies bounded-continuous integrals rather than using unwarranted generic measure extensionality. `CompactMetricVague` proves one-point second countability/pseudo-metrizability and finite-measure Borel/evaluation facts for compact second-countable hosts.

`Phase85Network` constructs a global countable network from fixed-mass boxes: each basis image is $A_n$ intersected with the global filled preimage of an ambient weak-open set. The representative is then shown Borel measurable from mass-filled sections on closed compact boxes and exact `comap_massFilledVagueMeasure`, using `borel_comap` rather than a global continuity/homeomorphism. `NetworkBorel` extends this to the countable product, while `Phase85Assembly` uses pseudo-metrizability for HasOuter and cemetery-free separation to discharge hsep. It has no `BorelSpace`, `T2Space`, `HasOuterApproxClosed` or convergence premise left in its public statement.

Phase-8.4 verified a genuine limit to broader β generality rather than manufacturing an instance: HasOuter would require perfectly normal β, while weak measure dual equality cannot separate a non-Radon Borel measure from its different RMK regularization. General first-countable compact Hausdorff hosts (Fremlin 439K) and closed non-Gδ examples refute those interfaces. None of these is a manuscript error or a counterexample to the metric `[0,1]` convergence.

R11 is still partial at the level of the full manuscript: nondegenerate highest/last-label transfer and full conditional/unconditional R16 spatial/triple convergence remain open, while goal #1 stays OPEN because A/B/C are not complete.

## Next exact targets

1. Transfer the genuine metric-host projective-vague limit to nondegenerate highest points and last labels, including unique-maximum/empty/multiplicity handling.
2. Instantiate R16's `hC` (conditional on full histories) from the new compact-support and projective-vague limits where its exact parameter/profile interfaces permit, and derive the spatial/triple limit without substituting the unconditional theorem for the conditional one.
3. Convert fixed-window PGF limits into Poisson/compound-Poisson law convergence and connect the general-a CDF input to random histories for R12 and a real-valued limit for R24.
4. Use completed R17/R18 and actual weak-limit inputs for R19 and Theorem A's polynomial moments, mean and variance.

Earlier complete foundation remains in force: deterministic B `eq:pgf`, fixed-window actual PGF limits and universal Gumbel CDF; R17 switched activity; and the full two-sided R18 switched tail.
