# BERW absorption — Lean core và báo cáo kiểm tra

Đây là bản Lean/Mathlib **một phần nhưng build sạch** cho bản thảo *Absorption times and late families in Bernoulli elephant random walks*.

## Điều hướng

- **Báo cáo và phạm vi:** [`REPORT.md`](REPORT.md)
- **Danh mục 27 kết quả:** [`claims.md`](claims.md)
- **Audit vấn đề:** [`issues.md`](issues.md)
- **Nguồn TeX nguyên byte:** [`source/BERW_absorption.tex`](source/BERW_absorption.tex)
- **Entrypoint Lean:** [`lean/Berw.lean`](lean/Berw.lean)
- **Axiom audit:** [`lean/audit.txt`](lean/audit.txt)
- **Build log:** [`lean/check.log`](lean/check.log)

## Tái chạy

Yêu cầu Lean 4.33.1 và Mathlib đã build trên `LEAN_PATH` (môi trường Open Math OS hiện tại đáp ứng sẵn).

```bash
cd reproductions/berw-absorption/lean
./check.sh

cd ../repro
./check.sh
```

Exit code `0` của `check.sh` đồng nghĩa: clean rebuild thành công của **136 modules**, audit `#print axioms` chạy được cho **1.102 axiom records (1.101 tên riêng biệt)**, và không có `sorry`/`admit`/`native_decide`/tiên đề riêng trong Lean source. Mọi record chỉ dùng `propext`, `Classical.choice`, `Quot.sound`. Trong giai đoạn campaign, lệnh này xếp hàng qua `flock` dùng chung để tránh quá tải 4 CPU.

## Các module Lean

| Module | Nội dung |
|---|---|
| `Berw/Defs.lean` | `B` trên ℤ, negative indices, `D`, `H`, `Φ` |
| `Berw/Recurrence.lean` | `B` recurrence, first difference, `1≤B_n`, `1≤H_n` |
| `Berw/Geometric.lean` | First-update recursion, uniqueness, mixture/geometric form |
| `Berw/Comparison.lean` | Hai phía bất đẳng thức tích hữu hạn |
| `Berw/Weights.lean` | `w`, `μ`, `κ`, `w(1)=1`, `∫w=(1−p)/λ` |
| `Berw/Lambda.lean` | Tồn tại–duy nhất nghiệm dương của phương trình chuẩn hóa `λ_p` |
| `Berw/Bounded.lean` | Tính đơn điệu, cận và giới hạn của `B_n` |
| `Berw/Thresholds.lean` | Step 1 của Theorem C: heterogeneous Bernoulli selection, min-ngưỡng, Laplace inner và variance bounds |
| `Berw/Window.lean` | PMF/kernel Markov của cửa sổ nhớ, nhãn họ, initial counts và một-bước expectation |
| `Berw/Initial.lean` | Gamma recurrence `h_t(k+1)=(1+t/k)h_t(k)` |
| `Berw/MittagLeffler.lean` | (5.2), product form và uniqueness của normalized recurrence |
| `Berw/GammaRatio.lean` | Gamma-ratio limit và hai-phía bounds toàn miền `t>−1` |
| `Berw/FullHistory.lean`–`Berw/FullProfile.lean`; `Berw/RpowUI.lean` | Actual full-memory process, normalized martingale/ML limit, positivity, real-order UI/moments và floor profile masses |
| `Berw/FullMGF.lean` | Genuine all-real exponential integrability và `E exp(tZ_p)=∑t^k/Γ(1+pk)` |
| `Berw/R2Explicit.lean`; `Berw/R2Law.lean` | Gaussian formulas và exact Gaussian `IdentDistrib` |
| `Berw/FullEmpirical.lean` | Full R23: actual empirical finite measures và a.s. weak convergence |
| `Berw/R18FullHistory.lean` | Actual full-history conditional increment transforms và uniform negative-moment bounds |
| `Berw/SwitchedWindow.lean` | Genuine switched coupling, second-half weight domination, R9 event identification và finite R18 left-tail bound |
| `Berw/R17Switched.lean` | Full R17: actual normalized total activity convergence in probability trên switched measures |
| `Berw/TheoremB.lean` | Uniform deterministic `eq:pgf` cho actual `E[y^{K_n}z^{A_n}]` từ R10, Fubini và Taylor variance |
| `Berw/FixedWindowPGF.lean` | Actual fixed-window joint/family PGF limits và exact Poisson PGF |
| `Berw/R18LeftAsymptotic.lean`; `Berw/SwitchedRightTail.lean`; `Berw/R18Tail.lean` | Full R18: left/right asymptotics và canonical two-sided exponential tail |
| `Berw/UniversalGumbel.lean` | Deterministic universal absorption Gumbel CDF limit và general-a `hcdf` |
| `Berw/TheoremCSelectedAverage.lean`; `Berw/TheoremCTightness.lean` | Full R10 selected averaging và all-m actual stochastic tight counts |
| `Berw/MarkedPPP.lean`; `Berw/R16SpatialPPP.lean` | Per-height marked PPP targets, finite-intensity spatial PPP/Cox laws và exact void formulas |
| `Berw/GlobalMarkedPPP.lean`; `Berw/R16GlobalCox.lean` | Global sigma-finite marked PPP/shared-history Cox laws |
| `Berw/TheoremCVagueTightness.lean`; `Berw/TheoremCFiniteStaircase.lean`; `Berw/CompactMoments.lean` | Projective-vague tightness, signed staircases và joint Laplace convergence |
| `Berw/TheoremCCompactLimit.lean`; `Berw/TheoremCVagueAssembly.lean`; `Berw/TheoremCLaplaceTopology.lean` | Finite-tail/joint transforms và tight separating-Laplace weak assembly, kể cả criterion không giả định Polish state |
| `Berw/TheoremCHeightIntegral.lean`; `Berw/TheoremCPeriodicTails.lean`; `Berw/TheoremCSequenceApprox.lean` | Exact height-intensity/tail identities, periodic mesh bounds, actual finite-tail tightness/TID và count-tail diagonal approximation |
| `Berw/TheoremCCompactTailPPP.lean`; `Berw/TheoremCActualGlobalLimit.lean`; `Berw/TheoremCGlobalVague.lean` | Actual joint finite-tail transforms tới global PPP và target vague-coordinate law với exact compact-support transform |
| `Berw/FiniteVagueTests.lean`; `Berw/AlternativeLaplace.lean`; `Berw/TheoremCVagueLawAssembly.lean` | Finite additive cemetery-free coordinate tests và actual Laplace convergence từng test; tight noOuter criterion |
| `Berw/CompactMetricVague.lean`; `Berw/VagueClassMeasureEquiv.lean`; `Berw/VagueClassMassSection.lean` | Compact-metric finite-measure topology, exact measurable equivalence và fixedmass sections |
| `Berw/NetworkBorel.lean`; `Berw/Phase85Network.lean`; `Berw/ReducedAssembly.lean`; `Berw/Phase85Assembly.lean` | Countable Borel networks, representative measurability và actual `[0,1]` projective-vague `ProbabilityMeasure.tendsto` |
| `Berw/GlobalTargetTightness.lean` | Target projective vague law tightness từ canonical slab Poisson counts |
| `Berw/TheoremCCompactSupportLimit.lean` | Actual arbitrary nonnegative continuous compact-support Laplace limit tới genuine global PPP; fixed-Level signed staircase và all-index count-tail diagonal |
| `Berw/TheoremCActualVectorGlobal.lean`; `Berw/ActualDisappearanceLaplaceMeasurable.lean` | Actual finite-tail vectors tới genuine restricted global PPP; measurability/integrability của arbitrary disappearance Laplace integrand |
| `Berw/TheoremCTargetTransform.lean`; `Berw/TopologicalStep2.lean` | Explicit κ–height–position target transform và topological staircase approximation patches |
| `Berw/R16ActualTailVectorLimit.lean`; `Berw/HighestSingleAtom.lean` | Actual R16 finite-tail vector distributional limits và degenerate one-atom highest-point stability |
| `Berw/R16DisappearanceTransport.lean`; `Berw/R16SwitchedProfile.lean`; `R16ConditionalPackage.lean` | Actual switched disappearance, exact profiles/mass cutoffs và conditional Cox packages |
| `Berw/R16ActualCoxTransport.lean`; `Berw/R16IntensityAlignment.lean`; `R16HighestTransfer.lean` | Conditional Cox/intensity và conditional highest/triple transfer |
| `Berw/EarlyActivity.lean`; `Berw/R8ActualLate*.lean`; `Berw/R8Complete.lean`; `Berw/R10Dependent.lean` | Full actual dependent R8/R10 early/late activity và joint observation products |
| `Berw/TheoremCStep1.lean` | Actual selected thresholds, floor deadlines, `+∞` handling và marked Laplace identity |
| `Berw/TheoremCHighest.lean`; `Berw/TheoremCHighestTopology.lean` | Unique highest mark, stability/continuity và exact highest-point law |
| `Berw/R20FirstStep.lean`; `Berw/R20MomentsComplete.lean` | Actual Bernoulli-first-step path law và exact preparation variances |
| `Berw/R24OppositeEnds.lean`; `Berw/R24TimeRate.lean` | Deterministic weights/log rates và conditional universal time-rate transfer |
| `Berw/R16Cox.lean`; `Berw/R16CoxCount.lean`; `Berw/R16SampledPosition.lean` | Actual random-rate Cox count and conditional count/profile joint laws |
| `Berw/FamilyMoments.lean`; `Berw/PolynomialComparison.lean`; `Berw/ConditionalComparison.lean` | R5/R6: mean recurrence, product-PGF moments và condExp comparison |
| `Berw/Renewal*.lean`; `Berw/Residual*.lean`; `Berw/TiltRoot.lean` | R7: tilt, renewal bounds và residual stationary law |
| `Berw/Activity.lean`; `Berw/Variance.lean`; `Berw/Tails.lean` | R17/R18: finite activity, martingale variance, scalar tail tools; stopping và uniform tail chưa xong |
| `Berw/Approximations.lean` | R26: explicit quantitative `eq:approx` cho actual discrete root |
| `Berw/InfiniteActivity.lean`; `Berw/ActivityLimit.lean` | Infinite-horizon martingale và moment activity dưới summability premise |
| `Berw/ObservationPGF.lean`; `Berw/PGFMoments.lean`; `Berw/TrajectoryMean.lean`; `Berw/TrajectorySecondMoment.lean` | Actual-trajectory common-time R5 và subcritical second-moment bound |
| `Berw/ResidualStep2Complete.lean` | Full residual renewal mixing Step 2, m-step minorization và TV contraction |
| `Berw/Dupper.lean`; `Berw/RenewalTail.lean`; `Berw/PhiDenominator.lean` | Full `eq:Dupper`, `B` tail và denominator substitution |
| `Berw/TheoremCLaplace.lean` | Taylor `1/2`, selected thresholds và initial-profile convergence |
| `Berw/RandomWindow.lean`; `Berw/RandomWindowMixing.lean`; `Berw/RandomWindowGumbel.lean` | Conditional thinning, random-index CDF mixing, actual Gumbel law và joint mixed rectangles |
| `Berw/R8Activity.lean` | Weighted mean budget và early/late activity-second-moment bridge |
| `Berw/GlobalAbsorption.lean` | R9 trên trajectory thật: absorption và survival bounds theo `V r^n` |
| `Berw/ActualActivity.lean` | Ionescu–Tulcea filtered BERW process, conditional birth means và actual moment block |
| `Berw/Dsharp.lean` | Full R7: sharp relative `D_n(j)` và literal `1+e` của `eq:Dsharp` |
| `Berw/R27.lean` | Full R27: finite-root lower bound và explicit two-sided `1−r` bounds |
| `Berw/R10Submission.lean` | Observation times, sharp-D substitution và uniform independent-product half của R10 |
| `Berw/MultivariateObservation.lean` | Full distinct-time R5 với actual joint observations và original-trajectory error |
| `Berw/TheoremCProcess.lean`; `Berw/TheoremCObservations.lean` | Actual canonical paths, extinction timelines, unique last label, marked configuration và joint extinction law |
| `Berw/TheoremCStep2.lean`; `Berw/TheoremCStep2Approx.lean` | Deterministic compactness/counts và strict-tail staircases cho actual marked measure |
| `Berw/TheoremACumulants.lean` | Hai logarithmic derivatives của limiting Gamma MGF |
| `Berw/R19TailMoments.lean` | Eventual R18 tail ⇒ uniform MGF/moments/UI và MGF convergence |
| `Berw/Audit.lean` | `#print axioms` cho mọi kết quả được report |

## Giới hạn quan trọng

Ba định lý chính A/B/C **chưa** được chứng minh toàn phần. R5, R7–R10, R13–R15, R17–R18 và R21–R23, R25–R27 đã đóng theo phạm vi nguồn. Global sigma-finite PPP/Cox, projective-vague tightness, exact intensity/tail identities, actual finite-tail vector limits, global target coordinates và conditional R16 transport đã được thêm vào clean audit. Theorem C đã có actual single-test arbitrary compact-support Laplace limit và actual projective-vague `ProbabilityMeasure.tendsto` trên `[0,1]`; vẫn thiếu nondegenerate highest transfer và full R16 `hC`/triple identification. B/R12/remaining moment packages vẫn `OPEN`.

Các checkpoint đã được push lên `ngocngophuoc/ngocngophuoc.github.io`, nhánh `main`, giữ nguyên website và lịch sử có sẵn. Chỉ các bản qua integration và audit mới được push.
