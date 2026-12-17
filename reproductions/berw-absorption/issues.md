# Audit các vấn đề trong chứng minh

## Kết quả

Chưa phát hiện lỗi toán học được xác nhận trong các bước đã rà soát. Không có ID `I…` nào được tạo; việc chưa hình thức hóa một kết quả **không** được tính là lỗi của bản thảo.

| Fatal | Major | Minor confirmed | Suspected |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |

## Phạm vi đã rà soát thủ công

- Chỉ số và điều kiện đầu trong `B_n`, `D_n(j)`, `Φ_n(j,z)`, đặc biệt `j=0`, `z=0,1`, và `B_n=0` với `n<0`.
- Phép thế `Φ_n=H_{n-j}/H_n`: cần mẫu khác không; từ `B_n≥1` và `0≤z≤1` suy ra `H_n≥1`. Bản thảo có đủ dữ kiện này, nên đây không phải issue.
- Hai bất đẳng thức tích trong Lemma 3.2, gồm empty product `U=0`.
- Các bước đếm/sai phân dùng trong R7–R10 và các phép đổi biến trong R18–R19 ở mức đọc thủ công, **chưa** được Lean xác nhận.
- Ví dụ `p=1/2`, hai biểu thức của hàm phân phối và moment Gaussian.

## Giới hạn

Đây chưa phải audit từng dòng của toàn bộ lập luận xác suất và giải tích. Các chứng minh về Markov chain mixing, vague tightness, Cox convergence, uniform integrability và hội tụ moment chưa được tái cấu trúc đầy đủ thành chuỗi Lean. Vì vậy không được kết luận “bản thảo đã được xác minh toàn bộ”. R22/R25 có một thành viên Kimi K3.1 Pro viết và một coordinator khác đọc lại, kiểm tra source fidelity và clean-rebuild; đây là model review riêng cho hai kết quả đó, không phải independent human review hay review toàn bản thảo.

## Tiến độ sau campaign bổ sung

- `Berw/Window.lean` (m3, cùng swarm): coordinator đã đối chiếu selection-before-removal và physical-slot sampling, fresh-build 16 declarations; không thấy lỗi trong phạm vi finite PMF/một-step mean. Chưa chứng minh R5/R6 hay tiệm cận nhiều bước.
- `Berw/MittagLeffler.lean` và `Berw/GammaRatio.lean` (m7, cùng swarm): coordinator đã đọc Euler Gamma identity, xử lý riêng `t=0` và `-1<t<0`, fresh-build 21 declarations. Không giải quyết stochastic R23. Integrated audit hiện có 73 records, exit 0.

- `Berw/Thresholds.lean` (m1, cùng swarm): coordinator đã soát min-top, strict tail inequalities, finite independence/unit atom và variance_sum_pi; fresh-build 14 audits. Đổi một header “Equation (5.2)” thành tên chính xác `eq:select`; không thay đổi chứng minh hay phát biểu. Integrated audit sau cả tám gói hiện có 159 records/158 tên riêng biệt, exit 0.


## Tích hợp tám gói: namespace và phạm vi

- `Renewal.lean` và `FamilyMoments.lean` dùng lại `B_le_inv_one_sub` chuẩn từ `Bounded.lean`; tên xác suất-specific được đổi thành `B_le_inv_one_sub_prob`. Các wrapper `B_monotone`, `tendsto_B` xử lý riêng `m=0`; `B_le_succ_of_nonneg` được dùng thay vì gọi nhầm phiên bản cần `m>0`.
- Trong `Activity.lean`, tên `Window`, `step`, `count` được đổi thành `BinaryWindow`, `shiftWindow`, `countOnes` để không xung đột với labelled `Window` kernel. Các bước build lỗi ở integration trên đã sửa và clean build cuối cùng exit 0.
- Những thay đổi này là tích hợp API, không phải lỗi toán học mới trong bản thảo; không mở issue mới về bản thảo.
- Các bước chưa có chứng minh sau swarm gồm residual matrix-power/mixing, `eq:approx`, R8–R10, exact history-to-PGF instantiation, PPP/vague limit, stopped/infinite activity, full R23, R19–R20 và toàn bộ Theorem A. Vì vậy swarm “solved” chỉ có nghĩa các submission tiền đề được chấm đạt, không phải mục tiêu A/B/C đã xong.

## Vòng hai: R26 và infinite activity

- m7 (`smxpyr32y`) chứng minh đầy đủ ba thành phần của `eq:approx` theo exact constants. Coordinator đọc toàn bộ mã, fresh-build 8 main audits và tái tính 153 inequalities với mpmath. R7 toàn phần vẫn chưa xong; matrix-power/mixing và Dupper/Dsharp vẫn OPEN. Câu R27 về lower bound `λ_m` và `1−r` được tách riêng, chưa formal hóa.
- m1 (`smxpyr32y`) chứng minh infinite-horizon R17 moment package. Coordinator đã kiểm tra L² construction, a.e. subsequence identification và dấu `R_n−R0`; hai tiền đề còn OPEN là exact filtered trajectory và summable expected activity từ R6. Đây không phải full Theorem A hay profile limit.
- Integration sửa một prefix import thành `Berw.InfiniteActivity`. Clean whole-project audit gồm **178 records/177 tên riêng biệt** exit 0; reproduction ba nhóm exit 0.

## Tích hợp tám gói tiếp theo của phase 2

- Trajectory truth (m3): chứng minh actual first identity, common-time PGF comparison và raw second-moment bằng common affine denominator, không cắt bậc Phi. Chưa toàn bộ multivariate R5 hay global activity budget.
- Residual mixing (m4): xác minh kernel powers, minorization, ℓ¹ contraction, amplitude từ tilt root và extra-block rate C/m exp(-c·n/m). Một lỗi gọi `bash check.sh` qua PATH và một foreground timeout khi review đã được khắc phục; rerun thành công với 17 core axiom records.
- Dupper (m5): full two-sided estimate, B tail và denominator substitution; README của agent cũng xác nhận chưa có sharp relative D_n(j), nên R7 chưa xong.
- Theorem C profile (m6), random-window (m8), R8 activity (m2): đều đã qua clean build, giữ nguyên giới hạn là chưa R10/PPP/highest point, chưa CDF thật, chưa actual `U` và late R6/R7 instantiation.
- Integration repaired standalone imports, duplicate `D_nonneg` (đổi thành `D_nonneg_of_mono`) và `lambda_le_two_div_of_root` (tách thành `lambda_le_two_div_of_root_simple`). Clean whole-project audit hiện có **279 records / 278 distinct names** exit 0.

## Phase 3: R9 hoàn tất

m4 (`smxq0kvjc`) chứng minh R9 trên actual trajectory: early time được tách theo `n<j`, remaining-family empty factor được bound rồi transfer qua actual comparison; survival dùng trajectory mean và Markov bound. Coordinator independently rebuilt 10 records, đều chỉ standard axioms. R10, Dsharp, PPP và A/B/C không được gộp vào kết quả này. Integrated audit đạt 289 records/288 distinct names.

## Phase 3: actual filtered BERW và activity

m6 (`smxq0kvjc`) chứng minh Ionescu–Tulcea kernel, exact path marginals, conditional Bernoulli mean và summable expected occupancy. Coordinator độc lập fresh-build 13 declarations của actual moment block, đều chỉ standard axioms. `hAsum` không còn là giả thiết mở ở deterministic-window R17. Phần normalized full-history/probability limit vẫn chưa được giải; Theorem A/B/C không bị kết luận nhầm từ khối này. Root audit đạt 302 records/301 distinct names.

## Phase 3: năm gói bổ sung

- m7 đóng full R7/`Dsharp`, m5 đóng multivariate R5 trên actual distinct-time trajectory, m1 chứng minh Gamma cumulants. Coordinator kiểm tra giữ `(1-z)^2`, rate `p²/8`, deadline recording/marginal và hai termwise differentiations. Clean root build `jmxq20szc` đạt 328 records/327 distinct names.
- m2 xây actual canonical paths, exact joint extinction và deterministic unique-last-label; m8 chứng minh analytic tail-to-MGF/UI implication từ eventual R18. Cả hai được đọc, rebuild riêng (`jmxq229mn`) và chấp nhận với phạm vi hữu hạn/conditional rõ ràng. Chúng không đóng R10/PPP hay actual R18.
- Root build cuối exit 0 với **356 records/355 distinct names**, toàn bộ chỉ standard axioms và forbidden scan pass. Không phát hiện lỗi toán mới được xác nhận; các bước chưa chứng minh tiếp tục được ghi là OPEN, không tính là issue của bản thảo.
- R27 sau đó được coordinator chứng minh bằng explicit exponential estimates; full clean audit là **360 records/359 distinct names**. Không có issue mới được xác nhận.
- m3 (`smxq0kvjc`) chứng minh actual full-memory process, normalized martingale limit/positivity, real-order UI/moments và profile-mass limits. Coordinator đặc biệt kiểm tra zero-based indexing và không đồng nhất CDF mass với weak convergence. Bảy module, 18 audits và root clean build đạt **378 records/377 distinct names**; empirical weak topology và MGF series vẫn OPEN.
- m8 (`smxq2qz95`) chứng minh deterministic Theorem C Step-2 geometry/count/approximation estimates. Coordinator kiểm tra strict/non-strict levels và arbitrary tail-indicator tests; 13 records và clean root audit **391/390** đạt. Stochastic tightness và vague/PPP convergence chưa được suy ra.
- m4 (`smxq2qz95`) chứng minh actual all-real MGF series và genuine exponential integrability. Coordinator kiểm tra absolute block summability, Bochner interchange và ENorm companion; root audit **404/403** đạt. Phần này đóng MGF-series nhưng không đóng empirical weak topology.
- Các gói tiếp theo đã chứng minh actual R18 increments, full early/late R8, canonical Step 1 và genuine empirical weak convergence. Coordinator reuse `one_sub_Phi_le_D` thay vì redeclare, lắp R8Complete với `δ=-log p`, và đối chiếu FiniteMeasure topology. Clean root audit tại checkpoint đó **454 records/453 distinct names**. **R8 và R23 đã hoàn tất**; R10, switched R18 và stochastic Theorem C limits vẫn OPEN, không ghi issue mới chưa xác nhận.
- m1 (`smxq2qz95`) hoàn tất observation-time/independent-product half của R10. Coordinator kiểm tra exact floor identity, sign root gap, log/product estimates và finite cutoff; full root audit **468/467** đạt. Dependent trajectory expectation chưa được thay bằng R8, nên R10/Theorem B chưa đóng. Phase 4 kết thúc 8 accepted component submissions.
- Bốn gói phase 5 đã tích hợp Gumbel/mixed rectangles, unique highest mark/target law, R20 total variance và R16 transforms/profile. Clean root audit **526/525** đạt. Một dependent-R10 candidate khác bị loại ở integration vì wrapper đồng nhất initial active `I` với observed `J`; cần hai tập riêng để giữ infinite-threshold/inactive-observation labels. Đây là giới hạn của candidate, không phải lỗi mới được xác nhận của bản thảo.
- Corrected two-set R10 wrapper và deterministic staircase đã chứng minh giải quyết khiếm khuyết trên, không phải issue của bản thảo. R2 law và R20 preparation moments được thêm, R24 deterministic rates được thêm. Full clean audit hiện tại **601/600** đạt; các switched absorption limits riêng vẫn OPEN.
- Highest topology, actual finite-dimensional Cox law, conditional profile pair và R24 time transfer đều được review/build riêng rồi integrate, không thêm giả định PPP/triple/absorption. Full clean audit hiện tại **643/642** đạt; switched R18/R17 và stochastic main-theorems vẫn OPEN.

- Coordinator's deterministic Theorem B repair was source-audited against `thm:window`: the public statement now uses the actual `y^{K_n}z^{A_n}` expectation and the correct `V/a` centering. The equal-sets R10 specialization is legitimate here because every initially active label is observed; it is not a revival of the rejected arbitrary-J/I simplification. Ten focused audits plus the integrated clean rebuild passed. No manuscript issue was found.
- Phase-6/m2 and m3 were independently read, compiled and source-checked. R17's normalized activity includes both initial and later ones; R18 acceptance is restricted to the finite left-tail block, with right-tail/asymptotic work explicitly open. The final clean root has **686 records/685 distinct declarations**, all standard-only. No new confirmed or suspected source issue was identified.

- Phase-7 source reviews found no manuscript error. `FixedWindowPGF` initially retained a derivable log-scale premise; after coordinator rejection it was proved internally and the corrected corollaries accepted. Left/right/top extinction events, R12 hcdf, arbitrary-J selected averaging, finite-support tightness and marked intensity/void formulas were checked against the source quantifiers. The coordinator’s two-sided R18 union proof passed the full **781-record/780-declaration** clean DAG with standard axioms only. Completed R18 is not generalized into Theorem A; finite/per-height spatial constructions are not claimed as global vague/PPP convergence.

- Phase-8 review found no new source error. Compact-limit and vague transport namespaces conflicted across members because each used the same generic extinction names; integration now uses explicit compatibility suffixes and `Berw.` imports, not hidden re-exports. Statement-level changes are confined to names.
- The abandoned direction m5/d4 has unresolved proof errors in height-intensity evaluation. These are development gaps, not manuscript issues. Only independently compiling components were integrated, and arbitrary compact-support/vague and R16 limits remain OPEN. Phase-8 clean root: **938 records/937 distinct declarations**, standard axioms only.
- Phase-8.1 review found no manuscript error. The six accepted components cover exact height/intensity identities, periodic tails, actual finite-tail/global transforms and vector laws, plus degenerate one-atom stability; they are not counted as full Theorem C or R16. The coordinator separately compiled and source-checked the three formerly unverified m3/m8/m4 artifacts: their explicit target-Laplace/profile, tightness/state-structure and target-coordinate premises were retained. No source-to-target vague convergence is inferred from target Laplace identities alone. The clean 120-module root has **996 records/995 distinct declarations**, all standard-only. Arbitrary compact-support assembly, actual vague convergence, full `hC` and nondegenerate highest transfer remain OPEN; these are formalization gaps, not confirmed source issues.
- Phase-8.2 accepted the actual arbitrary nonnegative continuous compact-support Laplace limit after an independent coordinator rebuild and source review of signed positive/negative staircases, full-measure target support and all-index count tails. An earlier m2 statement was rejected because it added `PseudoMetricSpace β`; the accepted m5 version has the original compact topological interface and only intended hV/profile assumptions, so this did not become a hidden hypothesis or manuscript issue. A support-specific helper was renamed during integration to avoid the generic m8 name; no proof statement changed. The clean 125-module root has **1.021 records/1.020 distinct declarations**, standard axioms only. Actual vague convergence, nondegenerate highest transfer and full conditional/unconditional R16 remain OPEN. These are still formalization gaps; **0 fatal, 0 major, 0 minor confirmed, 0 suspected** manuscript issues remain.
- Phase-8.3–8.5 add an actual `ProbabilityMeasure.tendsto` for projective-vague disappearance laws to the global target on `Set.Icc (0:ℝ) 1`, with only the intended hV/weak-profile stochastic inputs. It is not inferred from mere target transforms: actual finite-test limits, source/target tightness, and noOuter convergence are all proved. Countable Borel networks come from compact fixed-mass sections; exact `comap` removes cemetery mass, and representative Borel measurability uses `borel_comap` without claiming global continuity or a homeomorphism. The clean common build covers 136 modules and 1.102 records/1.101 distinct declarations, standard axioms only.
- General-β failures of the earlier interface are documented rather than concealed. HasOuter implies every closed set is Gδ, and therefore perfect normality on these closed slices. Standard compact non-Gδ hosts and Fremlin 439K's ZFC first-countable compact Hausdorff non-Radon space show the premises cannot be discharged in generality; ordinary weak Borel integrals can fail to identify a non-Radon measure from its distinct RMK regularization. These are **formalization/interface limitations**, not errors found in the manuscript, and the metric `[0,1]` proof deliberately does not rely on them. No new fatal/major/minor or suspected manuscript issue is recorded. Nondegenerate highest/last-label transfer, full conditional/unconditional R16, and all remaining A/B/C components are still open.
