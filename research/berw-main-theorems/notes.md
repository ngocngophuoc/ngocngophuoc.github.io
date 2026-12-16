# Ghi chú tiến độ

Mục tiêu chỉ được coi là xong khi cả ba phát biểu A/B/C trong `problem.md` được hình thức hóa sát nguồn, chứng minh bằng Lean mà không giả định thêm ở các bước thuộc lập luận của bản thảo, và audit không có `sorry`/custom axiom. Một phát biểu dùng nguồn ngoài đúng cách phải ghi rõ nguồn và đối chiếu nó.

1. R25 (`exists_unique_lambda_integral`, `exists_unique_lambda`) được m8 của Ultramath `smxpx7b5w` chứng minh. Coordinator đã đọc toàn bộ `Berw/Lambda.lean` và rerun private clean build + 10 axiom audits (`log` trong `.scratch/berw-abc/m8-judge-check.log`). Module đã tích hợp tại `reproductions/berw-absorption/lean/Berw/Lambda.lean`. Đây chỉ là tiền đề R25, không phải A/B/C.

2. R22 (`B_prob_mono`, `B_prob_le_inv_one_sub`, `tendsto_B_prob_inv_one_sub` và các dạng tổng quát) được m6 của cùng swarm chứng minh. Coordinator đã đọc chứng minh và rerun 9 axiom audits (`log` trong `.scratch/berw-abc/m6-judge-check.log`). Module đã tích hợp tại `reproductions/berw-absorption/lean/Berw/Bounded.lean`. Đây chỉ là tiền đề R22, không phải A/B/C.

3. Trước campaign: kernel R21/R4/R5/R13/R14/R15 đã build sạch và 1,614 phép kiểm tra hữu tỷ chính xác đã chạy (`reproductions/berw-absorption/repro`). Sau tích hợp R22/R25, `./check.sh` exit 0 với 36 tên định lý/helper, tất cả chỉ có `propext`, `Classical.choice`, `Quot.sound`. Không có A/B/C được chứng minh từ các tiền đề này.

4. Các khoảng trống chính còn lại: mô hình xác suất đúng cho window Markov dynamics; toàn bộ R6–R12 (Theorem B/C); full-history profile R23, activity/tails/moments R16–R20; và việc ghép chúng thành R1. Swarm đang phân công tám hướng riêng. Coordinator giữ statement fidelity và integration; không sử dụng theorem «verified» chỉ vì có phát biểu `def`.

5. Gói tiền đề giải tích R23 được m7 chứng minh: recurrence/(5.2), `tendsto_initialH_div_rpow`, hai-phía Gamma-ratio bounds và recurrence-to-moment bridges đúng trên toàn miền `t>−1`. Coordinator rebuild `Initial` từ source và cả hai module mới, tự chạy 21 axiom records (`.scratch/berw-abc/m7-judge-check.log`). Đã tích hợp `Berw/MittagLeffler.lean`, `Berw/GammaRatio.lean`; source-fidelity riêng `lean/GammaRatio-FIDELITY.md`. A.s. limit, UI, stochastic moment limit và empirical-profile convergence vẫn OPEN.

6. Mô hình cửa sổ Markov nhãn họ từ m3: `Window m ι` oldest-to-newest, PMF chọn physical slots với mass `b` mỗi occupied slot và phần còn lại no-copy, advance copy trước/xóa sau, trajectory, non-resurrection, initial counts, sum of family counts và expectation một bước. Coordinator fresh-build và 16 audits (`.scratch/berw-abc/m3-judge-check.log`). Đã tích hợp `Berw/Window.lean`. Nó chưa chứng minh multi-time comparison R5/R6, Theorem B/C hay A.

7. Sau hai tích hợp trên, whole-project `./check.sh` exit 0 với **73** audit records, tất cả chỉ ba tiên đề chuẩn. A/B/C vẫn chưa được chứng minh.

8. R11 Step 1 được m1 chứng minh trong `TheoremC.lean`: PMF lựa chọn Bernoulli không đồng nhất, min-ngưỡng top khi rỗng, eq:select, joint-label survival, CDF/expectation identity, bounded continuity và variance. Coordinator đã xóa build cũ và chạy lại 14 audits (`.scratch/berw-abc/m1-judge-check.log`). Integration dùng tên `Berw/Thresholds.lean`, sửa heading tài liệu từ “Equation (5.2)” thành `eq:select` duy nhất. Whole-project audit 87 records exit 0. R10, Taylor argument, vague/PPP convergence và last-label law vẫn OPEN.

9. R5/R6 analytic package (m5) được chấp nhật: concrete recurrence-to-mean bridge, `Phi_second_deriv_one`, polynomial second-derivative comparison, và condExp/telescoping. Coordinator fresh-build 24 audits. Các giả thiết history/PGF instantiation vẫn OPEN, nên không đóng full R5/R6 hay Theorem B. Tích hợp khử trùng `B_le_inv_one_sub` bằng `B_prob_le_inv_one_sub`, đặt alias rõ `B_le_inv_one_sub_prob`.

10. Renewal package (m2) được chấp nhật: tilt existence, Step 1 recursion/bounds, residual-life row sums/stationary law, Step 3 exact tilted sums và B∞ substitution. Coordinator fresh-build tất cả modules và 28 axiom records. Chưa có matrix-power/mixing/TV contraction, `eq:approx`, Dupper/Dsharp hoặc R8–R10. Tích hợp dùng `Bounded` chuẩn, wrapper `B_monotone`/`tendsto_B` có trường hợp `m=0`, tên riêng `B_le_succ_of_nonneg`.

11. R17/R18 finite prerequisites (m4) được chấp nhận: path activity identities, conditional expectation/martingale/Bernoulli variance bounds, exact scalar chord/exponential-power estimates. Chưa stopped/infinite activity, process-specific birth-kernel on Window, actual global tail bound hay Theorem A. Tích hợp đổi `Window`/`step`/`count` thành `BinaryWindow`/`shiftWindow`/`countOnes` để tránh xung đột PMF kernel.

12. Sau integration sửa beta-reduction, duplicate declaration và binder mismatches, whole-project `./check.sh` **exit 0** với **159 axiom records /158 tên riêng biệt**. Tám submission của swarm `smxpx7b5w` đều được judge chấm và tích hợp; swarm kết thúc solved ở nghĩa các submission tiền đề đạt, không phải mục tiêu A/B/C đã xong. Goal #1 vẫn OPEN.

13. R26 (`eq:approx`) được m7 của swarm `smxpyr32y` chứng minh đầy đủ dưới dạng explicit bounds: right-mesh bracketing nghiệm rồi convexity và cell errors. Coordinator đã đọc toàn bộ 43 KB mã, fresh-build 8 main axiom audits (`.scratch/berw-abc/m7-phase2-judge.log`), kiểm tra literal positive denominator ở `j=1`, và tái tính 153 inequalities (40-digit mpmath). `repro/check_approximations.py` lưu lại phép kiểm này; reproduction mới exit 0. R26 đã chứng minh nhưng R7, mixing, Dupper/Dsharp, R27 và A/B/C vẫn chưa hoàn tất.

14. Infinite-activity moment package được m1 của cùng swarm chứng minh: L² martingale limit, pathwise infinite activity/birth identity, exact mean và `Var N≤E N/(1-p)^2` từ summable expected activity và conditional birth means. Coordinator rebuild 11 audits (`.scratch/berw-abc/m1-phase2-judge.log`) và kiểm tra việc giữ `R_n−R0` thay vì mất boundary term. Hai tiền đề còn OPEN là actual filtered BERW trajectory và `hAsum` của R6; full profile limit/Theorems A/B/C chưa được kết luận.

15. Sau tích hợp R26 và activity (sửa prefix import `InfiniteActivity` thành `Berw.InfiniteActivity`), whole-project audit exit 0 với **178 records/177 tên riêng biệt**. `repro/check.sh` ba nhóm outputs cũng exit 0. Mục tiêu #1 vẫn OPEN.

16. Phase-2 m3 chứng minh trên actual `trajectory`: common-time R5, exact first identity và raw second-moment subcritical. Đúng hướng là khử affine denominator của `Phi` thay vì cắt bậc như polynomial; coordinator đã đọc proof substitution và rebuild 10 central audits (`.scratch/berw-abc/m3-phase2-judge.log`). Chưa giải multivariate R5 hay toàn bộ global-expected-activity product.

17. Phase-2 m4 chứng minh residual Step 2 thật: exact matrix-power last renewal, two-case minorization, Doeblin TV contraction, amplitude từ tilt root và extra-block. Coordinator đọc all-times/extra-block và chạy lại thành công job `jmxq01534` với 17 axiom records. Lỗi gọi `bash check.sh` qua PATH và timeout trước đó đã ghi nhận/khắc phục, không phải lỗi toán. Step 2 không dùng eq:approx làm assumption.

18. Phase-2 m5 chứng minh full `eq:Dupper`, B tail bằng block telescoping và PGF denominator error. Coordinator clean-check `jmxq027aw` thành công, 19 declarations chỉ standard axioms. Sharp relative `D_n(j)` vẫn thiếu nên R7/Dsharp chưa được đóng.

19. Phase-2 m6 chứng minh sharp `1/2` Taylor estimate bằng iterated derivatives và independent threshold selection với label-dependent positions. R10/PPP/highest-point chưa có; 14 Laplace audits qua kiểm tra. Phase-2 m8 chứng minh actual conditional thinning `y^K z^A`, exponent variance, tightness/tails và random-V CDF mixing; Theorem B/Corollary chưa gắn CDF thật, 22 audits khác cũng đạt.

20. Phase-2 m2 chứng minh weighted mean budget và full early/late activity-second-moment mechanics trên literal occupancy. Coordinator fresh-build 19 audits. Vẫn cần actual `U`, trajectory `hmeanD` fit với initial labels, late R6/R7 instantiation và Prop 4.2 assembly; không nhầm đây là full R8.

21. Toàn bộ tám submission phase 2 đã tích hợp, gồm prefix fixes (`PGFMoments`, `TrajectoryMean`, `TrajectorySecondMoment`, `RenewalTail`, `PhiDenominator`, `RandomWindowMixing`), namespace fixes (`D_nonneg_of_mono`, `lambda_le_two_div_of_root_simple`). Clean root DAG audit thành công: **279 records/278 tên riêng biệt**, không pending placeholder. Goal A/B/C vẫn OPEN. Hai danh mục bổ sung R26 (exact) và R8/R12 (partial) đã được phản ánh trong report: tổng 27 IDs, 17 formalized, 7 exact and 10 partial.

22. R9 (`eq:global`) đã hoàn thành do m4 phase 3 viết, không phải bridge. `R9_absorption_bound` và `R9_survival_bound` dùng actual trajectory/PGF comparison tại `z=0`; `Dlower_of_lifetime_le_time` xử lý domain j≤n thay cho m≤n và `n<j` cho phi factor 0. Coordinator đọc proof và rebuild 10 audits chỉ standard axioms (`phase3-m4-global.log`). R10/Dsharp/A/B/C vẫn OPEN. Integrated audit 289 records/288 distinct names; report ghi nhận 27 IDs: 18 formalized, 8 complete, 10 partial.

23. Actual filtered BERW process/moment block (m6 phase 3) đã được chứng minh: `choiceTrajectoryMeasure` theo Ionescu–Tulcea trên parent choices, `condExp_pathNext_test`, arbitrary-test marginal equality, và summable expected occupancy từ lifetime bound. `actual_activity_mean_variance` chỉ cần `0<p<1` và initial window, không còn hAsum/hcond/update/absorption hypotheses. Coordinator rebuild thành công 13 declarations (`.scratch/berw-abc/phase3-m6-actual-activity.log`). Đây là deterministic-window R17 moment block thực sự, không phải full S∞ normalized profile limit. Root audit: 302 records/301 distinct names.
