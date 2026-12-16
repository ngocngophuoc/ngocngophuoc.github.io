# Báo cáo kiểm tra Lean — *Absorption times and late families in Bernoulli elephant random walks*

**Nguồn:** tệp TeX người dùng cung cấp, SHA-256 `67795ce69f1f764b5e47f6ccbee19747ab291d4bbdc9c216bf0ca35efd5ba0ef`, nhận ngày 2026-12-16. Tác giả để trống trong tệp; không có số phiên bản.

> **Trạng thái:** ít nhất **27** kết quả trọng yếu được lập danh mục (inventory một phần); **18** được hình thức hóa toàn bộ hoặc một phần; **8** được chứng minh đúng như khẳng định đã chọn trong bản thảo (**0** từ giả định ngoài, **7** theo chứng minh của bản thảo); **0** bị bác bỏ; **10** chỉ được chứng minh ở dạng thu hẹp/tiền đề; **0** được hình thức hóa nhưng bỏ dở bằng `sorry`. Issues: **0 fatal, 0 major, 0 minor confirmed, 0 suspected**. Reproduction: **3/3** nhóm kiểm tra đạt. **Các định lý chính A, B, C chưa được chứng minh trong Lean.**

## 1. Bản thảo và phạm vi

Bản sao nguyên byte nằm ở `source/BERW_absorption.tex`; chi tiết nguồn ở `source/SOURCE.md`. Công việc hiện tại tập trung vào:

- recurrence và closed form của branching generating function ở §3.1;
- bất đẳng thức tích hữu hạn dùng trong §3.2;
- hai phép tính weight `w` ở §1–§2;
- Gamma recurrence mở đầu chứng minh Lemma 5.1;
- kiểm tra số cho recurrence và ví dụ `p=1/2`.

Chưa hình thức hóa mô hình xác suất đầy đủ của cửa sổ, absorption time, family point process, hay topology/weak convergence. Vì vậy đây là một **core Lean kernel được kiểm chứng**, không phải bản formal hóa hoàn chỉnh của bài.

## 2. Kết quả chính và chiến lược

- **Theorem A (R1):** trích joint limit và moment từ profile full-memory, window PGF, activity và tail bounds.
- **Theorem B (R3):** làm mỏng nhãn, dùng product PGF rồi khử phương sai của tổng mũ ngẫu nhiên.
- **Theorem C (R11):** tính Laplace functional bằng ngưỡng ngẫu nhiên, chứng minh vague tightness và lấy điểm cao nhất.

Phần Lean hiện tại đi theo đúng chiến lược của Lemma 3.1: định nghĩa `B` bằng strong recursion, chứng minh first difference, viết `Φ=H_{n−j}/H_n`, kiểm tra first-update equation rồi chứng minh tính duy nhất. Lemma 3.2 đã có common-time comparison trên trajectory thật; trường hợp nhiều observation times và hệ quả đầy đủ của nó vẫn chưa được ghép.

## 3. Issues

Không có lỗi toán học được xác nhận trong phạm vi đã kiểm tra. Bảng issue rỗng; xem `issues.md` cho phạm vi và giới hạn của việc rà soát. Việc Lean yêu cầu giả thiết mẫu `H_n(z)≠0` được giải quyết bằng chính cận `B_n≥1`, `0≤z≤1`; đây không phải lỗi của bản thảo.

## 4. Reproduction

| Nhóm | Phương pháp và bằng chứng | Expected / tolerance | Observed | Kết luận |
|---|---|---|---|---|
| Recurrence và product bound | `repro/check_recurrences.py`; bảng output `.txt`; tính lại độc lập bằng `Fraction` | Mọi equality chính xác; tolerance `0`; mọi inequality đúng | **1,614** checks đạt: `m=1..4`, ba giá trị `p`, `n=0..8`, `j=0..m`, bốn giá trị `z` | Agree trên miền hữu hạn đã khai báo |
| Ví dụ `p=1/2` và weights | `repro/check_explicit.py`; SymPy + mpmath 50 digits | Moment bậc `0..30` trùng symbolic; sai số quadrature `<1e−30`; `w(1)=1` sai số `<1e−40` | Tất cả đạt; `λ=1.25643120862616967698…`, `C_p=0.42191678282618506211…` | Agree cho các biểu thức đã so sánh |

| eq:approx (R26) | `repro/check_approximations.py`; `repro/check_approximations.txt` | Các explicit bound đúng sai số `<1e−25` (dấu `<1e−30`) | **153** inequalities đạt tại `p=1/4,1/2,4/5`, `m=2,3,10`, mọi `j≤m` | Agree trên bounded cases đã khai báo |

Giá trị `C_p` trên là kết quả tính lại độc lập, không phải một số in sẵn trong bản thảo. Quadrature không được xem là chứng minh interval arithmetic.

## 5. Trạng thái Lean

“Exact” nghĩa là khẳng định có phạm vi hẹp đã chọn khớp nguồn. “Modified” nghĩa là chỉ nội dung đại số được formal hóa; không được đọc là toàn bộ kết quả xác suất đã được chứng minh.

| ID | Nhãn nguồn | Tên Lean | Fidelity | Proof status | Proof fidelity |
|---|---|---|---|---|---|
| R1 | Theorem A | — | Not formalized: cần full probability/topology stack | Not proved | n/a |
| R2 | Explicit `p=1/2` | — | Chỉ reproduction bằng SymPy/mpmath | Not proved in Lean | n/a |
| R3 | Theorem B | — | Not formalized | Not proved | n/a |
| R4 | Lemma 3.1 | `B_rec`, `Phi_eq_H_div`, `Phi_recursion`, `generatingFunction_eq_Phi`, `Phi_geometric_decomposition`, `Phi_at_zero` | **Modified:** recurrence và closed form chính xác; chưa formal hóa random branching process/probability space | **Proved algebraic formulation**, không dùng giả định ngoài | Follows the paper |
| R5 | Lemma 3.2 | `comparison_product_bounds`, `conditional_product_step_bounds`, `integral_conditional_step_bounds`, `expectation_comparison_of_conditional_steps`; `trajectory_pgf_comparison`, `remainingProduct_advance`, `remainingProduct_succ`, `integral_remainingProduct_step` | **Partial:** common-time R5 trên actual trajectory được chứng minh (independent product, one-step condition và exact quadratic error). Multivariate/different-time R5 vẫn OPEN | **Proved actual common-time comparison**; phase-2/m3, clean rebuild 10 central audits | Follows the common-time case; chưa toàn bộ multivariate R5 |
| R6 | `eq:first`, `eq:second` | `trajectory_mean`, `trajectory_second_moment_subcritical`; `mean_eq_D_of_recursion`, `sum_D_range_add`, `tendsto_window_mean_subcritical`, `Phi_second_deriv_one`, `R6_second_moment_bound_of_pgf_comparison`; `window_mean_partial_sum_le` | **Partial:** actual-trajectory first identity và full raw `E A_N²` subcritical bound. Infinite expected-activity instantiation/multivariate extension vẫn cần ghép | **Proved actual-history second-moment bound**; m5 analytic + phase-2/m3 + phase-2/m2 budget | Follows raw second-moment statement on actual trajectory; không kéo dài thành asymptotic B |
| R7 | Lemma 4.1 | `RenewalKernel.lean`; `ResidualStep2Complete.lean`: `exists_tiltedRenewal_step2_source_form`; `Dupper_explicit`, `B_infty_sub_le_explicit`, `one_sub_Phi_limit_factor_error`; R26 `eq:approx` | **Partial:** Step 1, full Step 2/mixing, `eq:approx` và full `eq:Dupper` + tail + denominator. **Chưa sharp relative `D_n(j)` estimate và `eq:Dsharp`** | **Proved substantive components**; R7/m2 và phase-2/m4 residual mixing, phase-2/m5 tail | Đã kiểm chứng Step 2 thật; ghép R7 còn lại |
| R8 | Proposition 4.2 | `R8Activity.lean`: `window_mean_partial_sum_le`, `early_sum_integral_sq_le`, `late_sum_integral_sq_le`, `r8_sum_occupancy_sq_le_of_D` | **Partial:** weighted mean budget và full early/late analytic comparison trên literal `occupancy`; actual `U`, trajectory mean, late R6/R7 input và `eq:cost` chưa được ghép | **Proved quantitative bridge**; phase-2/m2, 19 audits | Follows the paper's R6/R7 mechanics; không phải full Prop 4.2 |
| R9 | `eq:global` | `R9_absorption_bound`, `R9_survival_bound`, `Dlower_of_lifetime_le_time`, `Phi_zero_le_exp_R9`, `remainingMean_le_R9` | **Exact:** actual trajectory, `P_η(T≤n)≤e^{-R9LowerConst p·Vr^n}` và `P_η(T>n)≤DupperUpperConst p·Vr^n`, đúng điều kiện thời gian | **Proved**; phase-3/m4, coordinator fresh-build 10 audits | Follows the actual comparison/early-lifetime proof |
| R10 | Proposition 4.3 | — | Not formalized | Not proved | n/a |
| R11 | Theorem C | `Thresholds.lean`; `TheoremCLaplace.lean`: Taylor `|Ee^{-Q}-e^{-EQ}|≤Var(Q)/2`, label-dependent means/variances, initial profiles, `tendsto_integral_exp_neg_selectedThresholdQ` | **Partial:** Step 1 selection và profile convergence đầy đủ dưới đúng position marks; chưa actual R10, PPP/vague tightness/highest-point joint law | **Proved selection/profile block**; `smxpx7b5w/m1` + `smxpyr32y/m6`, rebuild 14 Laplace audits ngoài base | Follows Step 1; Steps 2–3 vẫn OPEN |
| R12 | Corollary 2.1 | `RandomWindow.lean`: exact conditional thinning/exponent mean/variance; `RandomWindowMixing.lean`: cutoff error, weak convergence→tail bounds, `tendsto_randomWindow_gumbel_cdf_tests`, conditional-expectation pullout | **Partial:** actual finite thinning và bounded-test/CDF mixing đã xong; vẫn cần actual absorption CDF/hcdf và law-topology packaging | **Proved mixing components**; `smxpyr32y/m8`, coordinator rebuild 22 audits | Follows random-V argument; full Corollary chưa xong |
| R13 | Gamma recurrence | `initialH_succ`, `initialH_zero_order`, `initialH_one_order` | **Exact**, với `k≥1`, `t>−1` | **Proved** | Follows the paper |
| R14 | Weight identities | `integral_exp_mul`, `weight_zero`, `weight_eq_closed_form`, `weight_one` | **Exact**, giả định `λ≠0` và root equation | **Proved** | Follows the paper |
| R15 | Mean weight | `integral_weight` | **Exact** cho phép tính `∫w=(1−p)/λ` | **Proved** | Follows the paper |
| R16 | Corollary 5.1 | — | Not formalized | Not proved | n/a |
| R17 | Proposition 5.2 | `ActualActivity.lean`: `actual_activity_mean_variance`, `choiceTrajectoryMeasure`, `condExp_pathNext_test`, `integral_pathWindow_test`, `summable_expected_occupancy_choiceTrajectory`; `ActivityLimit.lean`: `activity_mean_variance_of_summable`, `exists_l2_sum_martingale_differences`, `infiniteActivity_eq_of_summable`; `Activity.lean`: `remainingWeight_step_add_count`, `activity_eq_initialWeight_sub_final`, `centered_births_sum_div`; `Variance.lean`: `variance_sum_martingale_differences`, `variance_sum_bernoulli_sub_le`, `variance_sum_bernoulli_sub_const_mul_le` | **Partial:** actual filtered BERW process qua Ionescu–Tulcea, summable expected activity và exact deterministic-window moment block. Chưa normalized empirical profile/probability limit | **Proved infinite-horizon moment bounds and actual filtered-process instantiation**; finite core `smxpx7b5w/m4`, infinite part `smxpyr32y/m1`, actual process `smxq0kvjc/m6`—13 audits for the actual block | Follows actual filtered process and moment/variance block; normalized profile/probability limit còn OPEN |
| R18 | Lemma 5.3 | `one_sub_exp_neg_mul_ge`, `rpow_mul_exp_neg_le`, `exp_neg_le_mul_rpow_neg`, `one_sub_exp_factor_pow_le_exp_neg` | **Partial:** exact scalar bounds, kể cả `θ^θe^−θ`; chưa conditional iteration, global bounds, negative moments của `Z_p` hay `P(|L_m|>x)≤Ce^{−θx}` | **Proved scalar analytic prerequisites**; m4 cùng swarm | Follows the scalar steps of the paper |
| R19 | `eq:mgf`, moments | — | Not formalized | Not proved | n/a |
| R20 | Bernoulli first step | — | Not formalized | Not proved | n/a |
| R21 | `eq:B`, first difference | `B_zero`, `B_rec`, `B_step`; hỗ trợ bởi `one_le_B` | **Exact:** integer recurrence, negative indices và first difference | **Proved** | Follows the paper |
| R22 | Monotone/bounded `B`, `B_∞` | `B_nat_mono`, `B_int_mono`, `B_le_inv_one_sub`, `B_le_inv_one_sub_int`, `tendsto_B_inv_one_sub`; các hệ quả `B_prob_*` | **Exact** với `0≤p<1`, `0<m`; dạng tổng quát `0≤b`, `0<m`, `mb<1` | **Proved**; Ultramath `smxpx7b5w/m6`, coordinator đọc và clean-rebuild lại | Follows the paper, chi tiết hóa phép hội tụ đơn điệu |
| R23 | Lemma 5.1 | `initialMean_succ`, `eq_initialMean_of_recurrence`, `tendsto_initialH_div_rpow`, `tendsto_initialMean_div_rpow`, `exists_initialMean_div_rpow_bounds`, hai recurrence bridges; chi tiết `GammaRatio.lean` | **Partial:** đúng (5.2), recurrence và Gamma-ratio asymptotic/bounds toàn miền `t>−1`; chưa có stochastic process/martingale/UI/profile | **Proved analytic prerequisites**; Ultramath `smxpx7b5w/m7`, coordinator đọc và rebuild 21 audits | Follows deterministic parts of the paper; full R23 remains open |
| R24 | Hai vị trí đầu/cuối | — | Not formalized | Not proved | n/a |
| R25 | Existence/uniqueness của `λ` | `continuous_weight_one`, `strictMono_weight_one`, `tendsto_weight_one_atTop`, `exists_weight_one`, `exists_unique_lambda_integral`, `exists_unique_lambda` | **Exact:** `0<p<1`; cả tồn tại/duy nhất và hai dạng phương trình | **Proved**; Ultramath `smxpx7b5w/m8`, coordinator đọc và clean-rebuild lại | Follows the paper, làm chặt IVT và tính đơn điệu |
| R26 | `eq:approx` | `finite_tilt_gap`, `finite_tilt_gap_const`, `discreteTiltMean_eq_approx`, `cumulativeTilt_relative_eq_approx`, `cumulativeTilt_relative_ratio_eq_approx`, `exists_discrete_root_all_eq_approx` | **Exact** dưới dạng uniform explicit inequalities cho `m≥2`, nghiệm thật của `tiltSum(p/m)` | **Proved**; Ultramath `smxpyr32y/m7`, coordinator clean-build 8 main audits và recompute 153 cases | Follows the integral/convexity argument of the paper |
| R27 | Câu sau `eq:approx` về `λ_m≥log(1/p)` và `1−r` | — | Not formalized; R26 không tự động chứng minh hai bổ đề này | Not proved | n/a |

Tổng cộng **279 axiom records** (278 tên riêng biệt) được liệt kê trong audit; con số này gồm các helper lemmas và không tương ứng với số kết quả của bản thảo. Các gói được chấp nhận từ swarm `smxpx7b5w` và tám gói còn lại từ swarm `smxpyr32y` đã được tích hợp. Đây là các tiền đề có kiểm chứng, không phải lời giải của toàn bộ A/B/C.

## 6. External assumptions

`Berw/External.lean` không khai báo giả định nào. Không có kết quả trích dẫn nào được dùng để đóng một goal. Các nguồn E1–E6 trong `claims.md` chưa được lấy/đối chiếu và không tham gia chứng minh Lean; không có small-case test nào cần thiết cho external assumptions.

| External axioms in Lean | Dùng bởi | Kết quả `#print axioms` |
|---|---|---|
| 0 | Không có | Chỉ `propext`, `Classical.choice`, `Quot.sound` cho cả 279 axiom records được audit |

## 7. Commands và versions

- Lean `4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).
- Mathlib: checkout đã build tại `/opt/mathlib` qua `LEAN_PATH`; toolchain `leanprover/lean4:v4.33.1`. Checkout không có `.git` hoặc revision metadata cho root package, nên **revision Mathlib hiện tại chưa xác định**; không lấy revision từ tài liệu offline cũ hơn.
- Python `3.12.14`, SymPy `1.14.0`, mpmath `1.3.0`.
- Clean build + audit: `cd reproductions/berw-absorption/lean && ./check.sh` — **exit 0**.
- Reproduction: `cd reproductions/berw-absorption/repro && ./check.sh` — **exit 0**.
- Full build log: `lean/check.log`; axiom records: `lean/audit.txt`; numerical outputs: `repro/check_recurrences.txt`, `repro/check_explicit.txt`.

Script xóa và tạo lại chỉ `lean/.build`, compile từng module theo thứ tự, chạy `Berw/Audit.lean`, rồi quét các token proof placeholder bị cấm. Tất cả lệnh build/audit đều trả về 0.

## 8. Chưa làm

- Chưa formal hóa đủ R1–R3, R5 (multivariate), R6 (global budget/product), R7 (Dsharp), R8, R10, R12, R16–R20, R23–R24, R27. **Không có A/B/C nào được tuyên bố đã chứng minh toàn phần**. Cần xây dựng probability process, conditional expectation, renewal/mixing estimates, asymptotic analysis, point-process topology và moment convergence.
- Chưa xác nhận E1–E6 với ấn bản gốc vì các kết quả Lean hiện tại không dùng chúng; không có phát biểu nào về tính đúng đắn của các citation này.
- Chưa chạy bất kỳ code nào của tác giả; chỉ chạy code mới viết trong `repro/`.
- R22 được viết bởi thành viên `m6` của Ultramath `smxpx7b5w` (`moonshotai/kimi-k3.1-pro`) và R25 bởi `m8`; coordinator đọc source, so với bản thảo, clean-rebuild riêng và đọc axiom output trước khi chấp nhận. Các gói còn lại ở vòng một được m1 (R11 Step 1), m2 (R7), m3 (window model), m4 (R17/R18), m5 (R5/R6) và m7 (R23) viết; coordinator cũng đọc và rebuild từng gói trước khi chấp nhận. Vòng hai: m7 của `smxpyr32y` chứng minh R26 và m1 chứng minh infinite-activity moment block; cả hai được coordinator đọc source và clean-rebuild. Không có reviewer người độc lập.
- Phiên bản Lean cũ đã đưa lên repo `ngocngophuoc/ngocngophuoc.github.io`, nhánh `main`, commit hợp nhất `a3da637ccabe657af440df671eac3251ecf7949e`. Các bổ sung A/B/C/dependencies mới sẽ chỉ được push sau khi đã build/audit. Không sử dụng mật khẩu, token hay SSH key.
