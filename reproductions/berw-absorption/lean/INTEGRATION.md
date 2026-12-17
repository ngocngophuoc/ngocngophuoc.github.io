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


## Phase 3: full R7, full multivariate R5 and Gamma cumulants

Integrated byte-identical accepted sources `smxq0kvjc/m7/Dsharp.lean`, `m5/MultivariateObservation.lean` and `m1/TheoremACumulants.lean`; their imports already used the proper root form. All 26 principal declarations were added to `Berw/Audit.lean`. Clean job `jmxq20szc` rebuilt the whole DAG and passed the forbidden scan: **328 records / 327 distinct names**, with only standard axioms.

R7 is now complete: the sharp relative `D_n(j)` and literal `1+e` version of `eq:Dsharp` preserve `(1-z)^2`, use the `p²/8` rate and discharge both roots. R5 is also complete for arbitrary distinct deadlines on the actual joint observation trajectory. The Gamma calculation supplies two logarithmic derivatives for R19 but does not prove probabilistic convergence. Theorems A/B/C remain open.


## Phase 3: actual canonical paths and analytic R19

Accepted `smxq0kvjc/m2` and `m8` after independent source review and rebuild job `jmxq229mn`. Integrated `TheoremCProcess.lean`, `TheoremCObservations.lean` and `R19TailMoments.lean`; the two standalone observation imports received `Berw.` prefixes, with no statement changes. Nineteen path/extinction declarations and nine tail/moment declarations were added to the central audit.

`berwPathMeasure` is the actual `Window.step` Ionescu–Tulcea law. The new results identify exact observation and joint-extinction laws and prove the deterministic unique last label at positive absorption. They do not prove R10, PPP/vague convergence or the limiting highest-point law. The R19 results derive uniform MGF/moment bounds, UI and MGF convergence from exactly the eventual R18 tail; actual BERW R18 remains open.

The final clean combined build exited 0 and passed the forbidden scan. Measured audit: **356 records / 355 distinct declarations**, all using only `propext`, `Classical.choice`, and `Quot.sound`. No external axioms were introduced.


## R27: two-sided finite-root decay

The coordinator added `R27.lean` directly from the integrated root bounds. It proves `−log p ≤ λ_m` and the explicit p-only estimate `(-log p)e^{-2/p}/m ≤ 1-r ≤ (2/p)/m`, including the packaged source-form quantifiers. The proof separates `t/m ≤ 2/(pm)` from `2/(pm) ≤ 2/p` and uses only `1+x≤exp x`. Four declarations were added to the central audit. The full clean DAG passed with **360 records / 359 distinct declarations**, all standard-only; A/B/C remain open.


## Phase 3: actual full-history R23 core

Accepted and integrated `smxq0kvjc/m3`: `RpowUI`, `FullHistory`, `FullMoments`, `FullConvergence`, `FullMomentLimits`, `FullUI`, and `FullProfile`. Independent review rebuilt all seven original modules and 18 audits before acceptance; integration only added `Berw.` import prefixes.

These files construct the genuine full-memory BERW by Ionescu–Tulcea, prove its conditional `h_t` recursion and normalized martingales, derive the almost-sure normalized limit and strict positivity, establish real-order UI and exact moments, and prove the floor-indexed profile-mass limit. They do not yet assemble empirical finite-measure weak convergence or the MGF series, so R23 stays partial and A/B/C stay open. The full clean root build passed with **378 records / 377 distinct names**, all standard-only. Phase 3 ended with eight accepted component submissions; “solved” is not a claim that the main goal is solved.


## Phase 4: deterministic Theorem C Step 2

Accepted and integrated `smxq2qz95/m8/TheoremCStep2.lean` after independent source review and a clean private build. Its 13 principal declarations are now centrally audited. The actual disappearance measure has exact finite label mass and upper-region counts; the file proves compact upper-level geometry, support vanishing below a real level, compact-rectangle/exhaustion comparisons and the `ε · count` approximation bound for arbitrary tests, including tail indicators.

These are deterministic ingredients only. Staircase approximation, stochastic count tightness and vague/PPP convergence remain open. The clean full DAG passed with **391 records / 390 distinct names**, all standard-only.


## Phase 4: actual Mittag–Leffler MGF series

Accepted and integrated `smxq2qz95/m4/FullMGF.lean` after checking absolute convergence, real-power integrability, exact integrated norms and the separate ENorm integrability argument. The 13 new central audits include `integrable_exp_fullLimit`, `integral_exp_fullLimit` and `hasSum_fullLimit_mgf`: for every real `t`, the actual full-history limit is exponentially integrable and its MGF is `∑ t^k / Gamma (1+p*k)`.

This completes the MGF-series component of R23, not the separate empirical weak-measure statement. The full clean DAG passed with **404 records / 403 distinct names**, all standard-only. The count uses an apostrophe-aware parser because one helper declaration itself ends in `'`.


## Phase 4: R18 increments, R8 activity, canonical Step 1 and full R23/R8

The following accepted packages were independently reviewed and rebuilt before integration:

- `smxq2qz95/m5/R18FullHistory.lean`: actual conditional increment transforms and uniform negative-moment estimates, 9 audits. Full switched-window `L_m` tails remain open. Intermediate root audit: 413/412.
- `m3/R8ActualLate.lean` and `R8ActualLateMain.lean`: actual late quadratic activity sum, 6 audits; and `m7/TheoremCStep1.lean`: exact floor deadlines, extended selections, actual marked Laplace identity and fixed-selection R5, 14 audits. Intermediate root audit: 433/432.
- `m2/FullEmpirical.lean`: genuine `FiniteMeasure` weak convergence of the actual weighted empirical profile, 11 audits. Together with the full-history core and MGF series, **R23 is complete**.
- `m6/EarlyActivity.lean`: actual early quadratic activity sum and canonical wrapper, 9 audits. Integration imports the identical `one_sub_Phi_le_D` from `R8ActualLate` instead of redeclaring it. The shared early/late/empirical build measured 452 records / 451 distinct names.

Finally, the coordinator's `R8Complete.lean` splits the total activity sum into early and late blocks, applies both proved estimates with `δ=-log p`, and inserts the result into the actual multivariate comparison. `actual_R8_dependence_cost` therefore closes **R8** with arbitrary distinct deadlines and p-only constants, not merely the early/late bridge.

The final clean DAG has **454 records / 453 distinct declarations**, all using only `propext`, `Classical.choice`, and `Quot.sound`; the forbidden scan passes. R10/Theorem B and the main A/C assemblies remain open.


## Phase 4: uniform R10 independent-product half

Accepted and integrated `smxq2qz95/m1/R10Submission.lean` after reviewing the finite-root/floor estimates, sharp-D substitution, finite-product logarithmic bounds and common finite cutoff. The 14 central audits are standard-only. `exists_uniform_prod_Phi_observationTime_error` constructs the continuous root for fixed `p,R,M` and the finite root for every `m≥2`, and proves the exact independent-product exponential with explicit `a^{-c}+log(a)/m` errors.

This does not yet identify the actual dependent trajectory expectation; completed R8 is the intended replacement input. Phase 4 ended with eight accepted component submissions, not a proof of A/B/C. Final clean root audit: **468 records / 467 distinct names**.


## Phase 5: Gumbel targets, highest-point law, R20 and R16

Integrated four independently reviewed packages:

- `smxq4hjji/m1/RandomWindowGumbel.lean`: actual Stieltjes Gumbel measure, log shifts and exact mixed joint rectangles, 14 audits. Intermediate total: 482/481. The final bridge retains `hcdf`; actual R12 weak convergence remains open.
- `m4/TheoremCHighest.lean`: unique highest actual extinction mark, exponential-to-Gumbel CDF and exact normalized-position independent highest-point law; and `m5/R20FirstStep.lean`: actual Bernoulli-first-step mixture, moments/MGF and total variance. Their 18+13 audits are standard-only; intermediate total: 513/512. Actual PPP convergence transfer and switched R20 remain open.
- `m7/R16Cox.lean`: exact Cox void/joint MGF transforms and actual normalized weighted positional limit, 13 audits. Conditional Cox process and full triple limit remain open.

The combined clean DAG passed with **526 records / 525 distinct names**, all standard-only.

A later dependent-R10 candidate was reviewed separately but not integrated: its uniform wrapper made the initial active set equal to the observed set. Full Proposition 4.3 needs separate initial `I` and observed `J⊆I`, including infinite-threshold labels with argument one. That gap is explicitly open, not a source issue and not a completed result.

## Phase 5–6: full dependent R10, staircases, Gaussian law and R20 moments

The corrected `smxq4hjji/m3/R10Dependent.lean` now separates initial `I` from observed `J⊆I`, preserving all initial weight. Its two-set independent identity uses `Phi_at_one` only on observation factors outside `J`. Together with the three-term actual R8 estimate, this completes R10 for canonical binary windows. Seven principal declarations were added; the intermediate root audit was 586/585.

Also integrated:

- `smxq4hjji/m2/TheoremCStep2Approx.lean`: actual strict-tail staircase construction and ε-times-count integral error, 12 audits.
- `smxq4hjji/m6/R2Explicit.lean`: exact all-real Gaussian/ML MGFs, mixed tail and moments, 29 audits; and `smxq5qnzz/m6/R2Law.lean`: exact `IdentDistrib`, image measure/CDF/MemLp equality from complex-MGF uniqueness, 5 audits. The five in-namespace audit names were prefixed with `Berw.` on integration.
- `smxq4hjji/m8/R24OppositeEnds.lean`: deterministic opposite-end weight and logarithmic rates, 12 audits.
- `smxq5qnzz/m1/R20MomentsComplete.lean`: strong measurability/L² plus exact preparation variances on both path laws, 10 audits.

The clean final DAG passes with **601 records / 600 distinct declarations**, all standard-only and no placeholders/custom axioms. R2/R20/R24 remain partial only where their separate stochastic absorption limit has not been assembled; Theorem B and the stochastic A/C assemblies remain open.


## Phase 6: highest topology, Cox law, conditional pairs and R24 transfer

Accepted and integrated after independent rebuild:

- `smxq5qnzz/m4/TheoremCHighestTopology.lean`: unique-highest stability and `ContinuousAt`, empty/singleton/top handling, and exact identification with the actual last family, 8 audits.
- `smxq5qnzz/m5/R16CoxCount.lean`: actual measurable Poisson Markov kernel with R23 rate, binding/composition, marginals and vacancy/joint ML evaluations, 18 audits. Spatial PPP/vague/disappearance convergence remains open.
- `smxq5qnzz/m8/R16SampledPosition.lean`: canonical sampled-position weak law, compact-space Slutsky and almost-sure joint fullCount/profile pair, 9 audits. The position sample is not identified with the last label or a full unconditional triple limit.
- `smxq5qnzz/m7/R24TimeRate.lean`: actual tightness/logarithmic rescaling and both endpoint time rates conditional on the explicit universal Gumbel premise, 6 audits. That premise remains open.

The final clean DAG has **643 records / 642 distinct declarations**, all standard-only and no placeholders/custom axioms. Theorem B, stochastic Theorem C/PPP, switched R18 and R17 remain open, with two phase-6 agents continuing on the last two directions.


## Phase 6 completion and deterministic Theorem B

Accepted after independent source review and private rebuilds:

- `smxq5qnzz/m2/SwitchedWindow.lean`: genuine switched coupling, second-half weight domination, exact absorption-event identification and finite uniform R18 left-tail estimate, 17 central audits.
- `smxq5qnzz/m3/R17Switched.lean`: genuine switched full-history activity convergence in probability including both initial and later counts, 16 central audits.

The coordinator also completed `TheoremB.lean`. Its public statement is the actual `E[y^{K_n}z^{A_n}]` estimate from `eq:pgf`, not merely a thinning-package approximation. R10 supplies each selected-label estimate; non-reappearance removes inactive labels' arbitrary deadlines; a measurable finite-coordinate Fubini lemma avoids any false countability assumption on the infinite path space; and the exponent variance gives the Taylor correction. Ten declarations, including `exists_deterministic_TheoremB`, were added to the central audit.

One initial integration-build attempt placed `R17Switched` before its `FullMGF` import and failed on the missing `.olean`; the build order was corrected. A mechanical check then found no out-of-order dependency among the 87 build modules. The subsequent complete clean rebuild and focused B audit both passed. Audit `jmxq8l4da` measured **686 records over 685 distinct declarations**, all standard-only, and the forbidden-token scan passed.

R17 is complete and the uniform `eq:pgf` is proved. R3 remains partial pending its Poisson/geometric and Gumbel consequences; R18 remains partial pending the left-tail asymptotic substitution and right tail. Theorems A, B and C are not complete.


## Phase 7: PGF/Gumbel corollaries, complete R18 and spatial components

All eight submissions of `smxq8u1ze` were independently read, compiled and axiom-audited by the coordinator; an initial extra logarithmic premise in `FixedWindowPGF` was rejected and then discharged before acceptance. Integrated modules:

- `FixedWindowPGF.lean`: actual joint/family PGF limits and exact Poisson PGF target, 5 central audits.
- `R18LeftAsymptotic.lean` and `SwitchedRightTail.lean`: actual left and canonical/right exponential tail estimates, 15+16 central audits.
- `UniversalGumbel.lean`: universal absorption CDF limit and general-a deterministic R12 input, 8 central audits.
- `TheoremCSelectedAverage.lean`: full two-set selected R10/disappearance Laplace approximation, 11 central audits.
- `TheoremCTightness.lean`: actual all-m stochastic tight counts and upper-rectangle bounds, 7 central audits.
- `MarkedPPP.lean`: per-upper-height marked PPP laws with the true intensity, compact-support exponent and rectangle/top void formulas, 19 central audits (source `PPP.lean` renamed only as a module).
- `R16SpatialPPP.lean`: finite-intensity spatial PPP/Cox laws on Giry counting measures with actual full-history/profile mixing, 13 central audits.

The coordinator additionally added `R18Tail.lean`, sharing the canonical continuous root, constructing every finite tilt root and applying the union bound to the strict left/right event. Its two-sided source-form exponential estimate is centrally audited. A combined incremental build exposed no name conflicts; a clean full rebuild then passed with **781 records over 780 distinct declarations**, all standard-only and with a clean forbidden-token scan.

**R18 is complete.** R3 still needs PMF/weak/compound-law and stochastic R12 identification; Theorem C needs global/vague convergence and highest-point transfer; R16 needs the full sigma-finite disappearance/triple limit. No main A/B/C package is complete.


## Phase 8: global vague/PPP infrastructure and R16 transport

Seven directions of `smxqbfyb1` were accepted after independent source proof review, private rebuild and source-fidelity checks. The eighth (arbitrary compact-support limit, m5/d4) was abandoned and remains open; it is not counted as a solution. Integrated modules and principal scopes:

- `R16HighestTransfer.lean`: varying-source Slutsky, conditional highest/triple law and finite-absorption last-label pair, 16 audits.
- `TheoremCFiniteStaircase.lean`: exact signed staircase representations and genuine finite-coordinate tightness/Laplace convergence, 23 main records.
- `TheoremCVagueAssembly.lean`: tight separating-Laplace criterion on Polish/Borel spaces and actual Giry/extinction measurability, 13 audits.
- `R16GlobalCox.lean`: shared-history sigma-finite Cox construction and void formulas, 15 audits.
- `GlobalMarkedPPP.lean`: global sigma-finite marked PPP, compact-support Laplace, bounded-below void/local-finiteness and integer projective restrictions, 16 audits.
- `TheoremCVagueTightness.lean`: genuine cemetery-free projective tightness, 13 audits.
- `TheoremCCompactLimit.lean`: compatible finite-tail/joint transforms and measurable-vector interfaces, followed by the seven-module R16 disappearance/profile/conditional-transport layer; m8's ordinary API remains available.
- `CompactMoments.lean`: compact-cube polynomial moment convergence and tight nonnegative-vector Laplace criteria, 11 audits.

Integration renamed only cross-module identifiers: `measurable_familyDeath_compactLimit`, `measurable_rescaledDeathTime_compactLimit`, `measurable_familyDeath_giry`, and `r16TransportWindowMeasurableSpace`; standalone imports received `Berw.` prefixes. All statement content is retained. A combined build and the complete clean 111-module rebuild passed with **938 records over 937 distinct declarations**, all standard-only, and the forbidden-token scan passes.

The abandoned m5 latest file is deliberately excluded as a completed compact-support theorem: height-intensity evaluation and unknown-constant errors remain in its log. Arbitrary discontinuous compact-test convergence, full vague weak convergence, R16 `hC` and its actual spatial/triple limit remain open. No main A/B/C package is complete.


## Phase 8.1: finite-tail limits, target coordinates and stability components

Six accepted modules were integrated from `smxqdtfsz`: `TheoremCHeightIntegral`, `TheoremCPeriodicTails`, `TheoremCCompactTailPPP`, `TheoremCActualGlobalLimit`, `R16ActualTailVectorLimit` and `HighestSingleAtom`. Their scope is respectively exact height/intensity evaluation; deterministic periodic-tail perturbations; actual joint finite-tail transforms to the global PPP; genuine actual selected/switched finite-tail vector distributional limits; and one-atom highest-point stability. None is promoted to the full arbitrary compact-support, vague, unconditional Cox or nondegenerate highest theorem.

The coordinator then independently compiled and source-audited the three previously unverified candidate files before integrating them:

- `TheoremCSequenceApprox` (m3): all-index actual finite-tail tightness, actual vector convergence in distribution from the explicit target Laplace/profile premises, and general count-tail diagonal Laplace approximation. It does **not** prove an arbitrary compact-support limit.
- `TheoremCLaplaceTopology` (m8): genuine tight Laplace-to-weak convergence under `T2Space`, `BorelSpace`, `HasOuterApproxClosed`, source/limit tightness and separating additive continuous tests. No `PolishSpace` premise is hidden in the final criterion. Supplying the source-state structure and test representation remains open.
- `TheoremCGlobalVague` (m4): measurable finite restrictions, the constructed global target law in projective vague coordinates, exact integer marginals and compact-support target Laplace identities. It does **not** assert source-to-target vague convergence.

Only the two standalone imports in `TheoremCActualGlobalLimit` required `Berw.` prefixes; the other accepted/candidate files were integrated byte-identically. The combined dependency-order check covers 120 modules with no internal ordering errors. The central audit now lists 996 records over 995 distinct declarations (the sole duplicate remains `Berw.B_le_inv_one_sub`). All records use only `propext`, `Classical.choice`, `Quot.sound`, and the clean build/forbidden-token scan passes.

The arbitrary nonnegative compact-support sequence limit, actual source-to-target vague convergence, full R16 `hC` and its spatial/triple law, and nondegenerate highest-point transfer remain explicitly open. No manuscript error was confirmed in these reviews, and no main A/B/C package is complete.


## Phase 8.2: actual arbitrary compact-support Laplace limit

`smxqfmoqd` ended with five accepted components, each independently source-read, freshly compiled and checked for standard-only dependencies by the coordinator. `m5/d1` proves the exact arbitrary nonnegative continuous compact-support Laplace limit from `selectedBerwPathMeasure`/`disappearancePointMeasure` to `theoremCGlobalPointProcess`: `exists_tendsto_compactSupport_selectedThreshold_global` and its root-premise form. It has only the actual hV/profile convergence inputs, no `PseudoMetricSpace` premise, and handles every index through the fixed-level actual uniform count tail. Signed Step-2 coefficients are split into nonnegative positive/negative components before using the accepted global finite-tail transforms. Target modifications are only off the full-measure bounded-height local-finiteness event, with target count tails from single-law tightness rather than a moment assumption.

The integrated support modules are:

- `TheoremCTargetTransform` (m3/d4): exact measurable/BCF arbitrary compact-support global target formulas and a product-intensity evaluation; target only.
- `ActualDisappearanceLaplaceMeasurable` (m7/d8): actual continuous-test integral measurability, selected-label sum identification and bounded integrability for all m.
- `TopologicalStep2` (m8/d7): compact-left uniform section equicontinuity and fixed-level staircase/error sequences, including all-index actual count-scaled approximation.
- `TheoremCActualVectorGlobal` (m6/d5): genuine restricted-global-PPP target with proved probability instance and actual finite-tail vector TID; hZlap is discharged by the accepted integer projective transform, leaving hV/hprofile only.
- `TheoremCCompactSupportLimit` (m5/d1): the full assigned single-test compact-support limit, not a vague-convergence statement or complete Theorem C.

The earlier m2/d2 submission built its final chain but was rejected because its public theorem added a `PseudoMetricSpace β` premise. It is not integrated as the main result; the accepted m5 topological formulation satisfies the original interface without appealing to the corrected m2 submission. m1 ended without a solution and m4 was stopped after the main acceptance; neither is accepted as a separate result.

Integration renamed the support-specific `exists_step2Staircase_approx_at_level_topological` in m5 to `exists_step2Staircase_approx_at_level_topological_of_eq_zero` so the more general m8 theorem keeps its accepted name. Its declaration, one call and one `#print axioms` line were renamed; no proof or statement changed. The four remaining accepted modules are byte-identical to their reviewed sources. The build-order sweep verifies 125 modules and the central audit adds all 25 new records, for **1.021 records over 1.020 distinct declarations**. The pre-existing duplicate is still only `Berw.B_le_inv_one_sub`. Clean build job `jmxqys9tv` exited 0; the forbidden-token scan passed, and an independent parser matched the exact central sequence of 1.021 records, including all 25 new records, with standard axioms only.

The arbitrary compact-support step is now proved. Actual source-to-target vague convergence, its projective separating-test packaging, nondegenerate highest-point transfer, and full R16 `hC`/spatial/triple convergence remain open; no main A/B/C package is complete and no manuscript error was confirmed.


## Phase 8.5: metric-host projective-vague convergence and Borel networks

The integrated chain contains the accepted components needed by the Phase 8.5 proof from `smxqzqxmb`, `smxr0hg9f` and `smxr1ft7k`. Other evaluated but duplicate/specialized support variants remain outside the shared DAG; this package does not assert that all earlier auxiliary directions or all general-β interfaces are completed.

- `FiniteVagueTests.lean`: list-indexed additive nonnegative cemetery-free evaluations, raw-family compact-support reduction, finite-measure/base-map transforms and separation under explicitly retained per-OnePoint `HasOuterApproxClosed`.
- `AlternativeLaplace.lean`: noOuter tight convergence. Cluster laws are selected inside compact-tail boxes, and only bounded-continuous integrals are identified, avoiding an unwarranted generic measure-ext premise.
- `TheoremCVagueLawAssembly.lean` (the candidate filename `Assembly.lean` renamed only at the module level): actual projective laws, finite-test source/target identities and fixed-/existential-root test convergence, plus the older explicitly conditional `of_interfaces` theorem.
- `GlobalTargetTightness.lean`: compact alive-mass boxes for the exact global target law, derived from genuine slab Poisson counts and their support events.
- `CompactMetricVague.lean`: second countability/pseudo-metrizability of one-point compactification from T2 locally compact second-countable spaces, dense bounded continuous evaluations, and exact finite-measure inducing/map Borel identities on a compact second-countable Borel host.
- `VagueClassMeasureEquiv.lean` and `VagueClassMassSection.lean`: the exact inherited measurable equivalence and mass-filled continuous sections on each alive-mass box, with precise integral/mass formulas and left-inverse quotient maps.
- `NetworkBorel.lean`: corrected standalone countable-network proof for Borel compatibility of countable dependent products, with no second-countability/outer premise.
- `Phase85Network.lean`: original-topology countable global networks. Every basis image on $A_n$ is described as $A_n$ intersected with the global filled-map preimage of an ambient weak-open set, measurable by evaluability rather than by assuming a continuous global section. For the reverse comparison, representatives are recovered on closed compact boxes by the continuous filled section and exact `comap_massFilledVagueMeasure`; `borel_comap` gives Borel measurability without needing a global vague/weak homeomorphism.
- `ReducedAssembly.lean`: noOuter convergence from Borel and a separating additive family, with source/target tightness and actual finite-test transforms.
- `Phase85Assembly.lean`: fixed-root and existential-root `ProbabilityMeasure.tendsto` of actual projective disappearance laws to `theoremCGlobalVagueLaw` on definitionally `Set.Icc (0:ℝ) 1`. Only `hV` and the weak initial profile remain stochastic convergence inputs. One-point pseudo-metrizability supplies `HasOuter`; cemetery-free integral separation supplies hsep; the global Borel-space instance is the proved mass-box network result, not a new instance declaration without evidence.

No general-β assertion is made. Phase-8.4 reviewed and independently verified the real obstructions: per-OnePoint `HasOuterApproxClosed` implies perfect normality of β (`HasOuter` implies every closed set is Gδ), and equality of measure weak-dual evaluations allows non-Radon measures and their distinct regularizations to be topologically indistinguishable. Fremlin 439K gives a ZFC first-countable compact Hausdorff non-Radon host; lexicographic-square and product-diagonal examples give closed non-Gδ obstructions. These are limitations of the earlier general interface, not errors in the BERW manuscript and not counterexamples to the concrete metric-host convergence.

Compatibility edits are only the `Berw.` prefixes and the module rename `Assembly.lean` → `TheoremCVagueLawAssembly.lean` with the corresponding import references. A cross-member/global declaration check found no existing declaration-name collision with these additions. Eleven modules are newly listed (136 modules in total). Central audit adds 81 records: 71 from the candidates' principal outputs, 7 exports of `CompactMetricVague` and 3 network definitions, for **1.102 records over 1.101 distinct declarations**. The sole pre-existing duplicate remains `Berw.B_le_inv_one_sub`. Clean build job `jmxr9r98m` and an exact central-output parser are the release gates, not the earlier isolated acceptance checks alone.

Actual projective-vague convergence on the paper's metric host is now proved at the stated scope. Nondegenerate highest/last-label transfer, full conditional/unconditional R16 Cox/triple assemblies, and the other A/B/C components remain open. No manuscript error is confirmed by these topology-interface results.
