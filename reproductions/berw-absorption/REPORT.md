# Báo cáo kiểm tra Lean — *Absorption times and late families in Bernoulli elephant random walks*

**Nguồn:** tệp TeX người dùng cung cấp, SHA-256 `67795ce69f1f764b5e47f6ccbee19747ab291d4bbdc9c216bf0ca35efd5ba0ef`, nhận ngày 2026-12-16. Tác giả để trống trong tệp; không có số phiên bản.

> **Trạng thái:** ít nhất **27** kết quả trọng yếu được lập danh mục (inventory một phần); **25** được hình thức hóa toàn bộ hoặc một phần; **14** được chứng minh đúng như khẳng định đã chọn trong bản thảo (**0** từ giả định ngoài, **13** theo chứng minh của bản thảo); **0** bị bác bỏ; **11** chỉ được chứng minh ở dạng thu hẹp/tiền đề; **0** được hình thức hóa nhưng bỏ dở bằng `sorry`. Issues: **0 fatal, 0 major, 0 minor confirmed, 0 suspected**. Reproduction: **3/3** nhóm kiểm tra đạt. **Các định lý chính A, B, C chưa được chứng minh trong Lean.**

## 1. Bản thảo và phạm vi

Bản sao nguyên byte nằm ở `source/BERW_absorption.tex`; chi tiết nguồn ở `source/SOURCE.md`. Công việc hiện tại tập trung vào:

- recurrence và closed form của branching generating function ở §3.1;
- bất đẳng thức tích hữu hạn dùng trong §3.2;
- hai phép tính weight `w` ở §1–§2;
- Gamma recurrence, Gamma-ratio asymptotics và limiting-MGF cumulants;
- kiểm tra số cho recurrence, ví dụ `p=1/2` và `eq:approx`;
- actual finite-path BERW process, distinct-time observations, extinction timelines và global absorption bounds;
- sharp renewal/PGF estimates, actual filtered activity moments, deterministic unique-last-label và analytic tail-to-MGF implications.

Đã có mô hình xác suất thật của cửa sổ và canonical paths, nhưng chưa có các normalized profile/product limits, PPP/vague convergence hay toàn bộ moment assembly. Vì vậy đây vẫn là một **Lean kernel được kiểm chứng cùng các thành phần xác suất thật**, không phải bản formal hóa hoàn chỉnh của bài.

## 2. Kết quả chính và chiến lược

- **Theorem A (R1):** trích joint limit và moment từ profile full-memory, window PGF, activity và tail bounds.
- **Theorem B (R3):** làm mỏng nhãn, dùng product PGF rồi khử phương sai của tổng mũ ngẫu nhiên.
- **Theorem C (R11):** tính Laplace functional bằng ngưỡng ngẫu nhiên, chứng minh vague tightness và lấy điểm cao nhất.

Phần Lean đi theo chiến lược của bản thảo: strong recursion cho `B`, `Φ=H_{n−j}/H_n`, actual physical-slot BERW trajectory, distinct-time joint observations và residual-chain mixing. R5 và sharp R7 đã hoàn tất; R8/R10 cùng final product/PGF assembly vẫn chưa được ghép. Canonical paths và deterministic last-label identities đã có, nhưng chúng không thay thế PPP/vague convergence.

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
| R2 | Explicit `p=1/2` | `R2Explicit.lean`: `actual_R2_half_mgf`, `actual_R2_mixedAbsorptionCDF`, `actual_R2_half_moment_eq_gaussian`; `R2Law.lean`: `actual_R2_half_identDistrib`, `actual_R2_half_map_eq_gaussian_abs`, `actual_R2_half_cdf_eq_gaussian_abs` | **Partial:** actual `Z_{1/2}` Gaussian MGF/moments/CDF-tail và exact `IdentDistrib` với `|gaussianReal 0 2|` đã chứng minh; switched-absorption limit của `L_m` chưa được gắn vào formula | **Proved exact limiting law and formulas**; phase-5/m6 + phase-6/m6, 29+5 audits | Follows Gamma duplication/all-real analytic MGF → complex MGF → law uniqueness |
| R3 | Theorem B | — | Not formalized | Not proved | n/a |
| R4 | Lemma 3.1 | `B_rec`, `Phi_eq_H_div`, `Phi_recursion`, `generatingFunction_eq_Phi`, `Phi_geometric_decomposition`, `Phi_at_zero` | **Modified:** recurrence và closed form chính xác; chưa formal hóa random branching process/probability space | **Proved algebraic formulation**, không dùng giả định ngoài | Follows the paper |
| R5 | Lemma 3.2 | `trajectory_multivariate_pgf_comparison`, `observationTrajectory_map_fst`, `observationFunctional_at_horizon`, `integral_observationActivity_sq_original`; common-time `trajectory_pgf_comparison` | **Exact:** actual distinct-time joint observations, arbitrary labels/deadlines và dominating horizon; independent initial product và quadratic error trên original BERW trajectory | **Proved**; phase-3/m5, coordinator review + clean DAG 11 audits | Follows the paper; không mở rộng thành `eq:cost`/R10 |
| R6 | `eq:first`, `eq:second` | `trajectory_mean`, `trajectory_second_moment_subcritical`; `mean_eq_D_of_recursion`, `sum_D_range_add`, `tendsto_window_mean_subcritical`, `Phi_second_deriv_one`, `R6_second_moment_bound_of_pgf_comparison`; `window_mean_partial_sum_le` | **Partial:** actual-trajectory first identity và full raw `E A_N²` subcritical bound. Infinite expected-activity instantiation/multivariate extension vẫn cần ghép | **Proved actual-history second-moment bound**; m5 analytic + phase-2/m3 + phase-2/m2 budget | Follows raw second-moment statement on actual trajectory; không kéo dài thành asymptotic B |
| R7 | Lemma 4.1 | `D_sub_sharp_main_abs_le`, `one_sub_Phi_Dsharp`, `exists_one_sub_Phi_Dsharp`, `one_sub_Phi_limit_sharp_factor_error`; `Dupper_explicit`; residual Step 2 và `eq:approx` | **Exact:** sharp relative `D_n(j)` và `eq:Dsharp` với p-only constants, literal `1+e`, `(1-z)^2` retained; roots được xây trong packaged theorem | **Proved**; phase-3/m7, coordinator review + clean DAG 10 audits | Follows Steps 1–3; rate `p²/8` từ `n-ℓ≥n/2`, zero main term xử lý riêng |
| R8 | Proposition 4.2 | `R8Complete.lean`: `actual_R8_activity_sum`, `actual_R8_dependence_cost`; `EarlyActivity.lean`: `actual_early_sum_observationActivity_sq`; `R8ActualLateMain.lean`: `actual_late_sum_observationActivity_sq` | **Exact:** actual distinct-time independent-product comparison với full early+late quadratic activity bound và p-only constants, arbitrary deadlines/arguments | **Proved**; phase-4/m3/m6 và coordinator assembly, clean DAG 2 central + supporting audits | Follows Prop 4.2; `δ=-log p` từ root bound, exact trajectory/canonical moment transfers |
| R9 | `eq:global` | `R9_absorption_bound`, `R9_survival_bound`, `Dlower_of_lifetime_le_time`, `Phi_zero_le_exp_R9`, `remainingMean_le_R9` | **Exact:** actual trajectory, `P_η(T≤n)≤e^{-R9LowerConst p·Vr^n}` và `P_η(T>n)≤DupperUpperConst p·Vr^n`, đúng điều kiện thời gian | **Proved**; phase-3/m4, coordinator fresh-build 10 audits | Follows the actual comparison/early-lifetime proof |
| R10 | Proposition 4.3 | `R10Dependent.lean`: `actual_R8_observationTime_cost`, `exists_uniform_actual_prod_observationTime_error`, `independentRemaining_selected_observationTime_two_sets`; independent `R10Submission.lean` | **Exact:** arbitrary `J⊆I`, actual trajectory from full initial `I` với `V≤Ma`, source exponential với explicit uniform `a^{-c}+log(a)/(m+1)` errors; all initial labels preserved | **Proved**; phase-4/m1 + phase-5/m3 corrected two-set wrapper, 14+7 audits | Follows eq:rtime, full actual R8 early/late cost and finite-product exponential assembly |
| R11 | Theorem C | `berwPathMeasure_selectedThreshold_laplace` (`TheoremCStep1`); `TheoremCStep2Approx.lean`: `exists_step2Staircase_compactSupport_approx`, `exists_unitInterval_step2_disappearance_integral_approx`; `TheoremCHighest.lean`: `highestPointLaw_real_rectangle`; `TheoremCHighestTopology.lean`: `tendsto_highestPointOfNonempty_of_unique`, `continuousAt_highestPointOfNonempty_of_unique`, `selectedHighestDisappearance_univ_of_absorption` | **Partial:** actual selected-threshold/Laplace, canonical highest mark, deterministic tail-staircase/count errors, unique-highest stability/continuity và explicit normalized-position/Gumbel target law đã chứng minh; chưa R10 averaging, stochastic tightness, vague PPP convergence và convergence transfer | **Proved finite-path, deterministic approximation and explicit limiting-law components**; phase-3/m2 + phase-4/m7/m8 + phase-5/m2/m4 | Follows Step 1, deterministic tail-staircase Step 2 và target-law Step 3; actual vague PPP limit vẫn OPEN |
| R12 | Corollary 2.1 | `RandomWindowGumbel.lean`: `standardGumbelMeasure_add_log_real_Iic`, `integral_randomWindowAbsorptionEvent_test`, `randomWindowLimitPair_real_prod_Iic`, `tendsto_randomWindowLimitPair_cdf_tests`; existing RandomWindowMixing | **Partial:** actual Gumbel law, independent joint rectangles và exact mixed CDF target đã chứng minh; hcdf absorption approximation, numerical error và conversion to joint TendstoInDistribution còn OPEN | **Proved limiting-law and mixing components**; phase-2/m8 + phase-5/m1 | Follows random-V/Fubini argument; hcdf vẫn explicit premise |
| R13 | Gamma recurrence | `initialH_succ`, `initialH_zero_order`, `initialH_one_order` | **Exact**, với `k≥1`, `t>−1` | **Proved** | Follows the paper |
| R14 | Weight identities | `integral_exp_mul`, `weight_zero`, `weight_eq_closed_form`, `weight_one` | **Exact**, giả định `λ≠0` và root equation | **Proved** | Follows the paper |
| R15 | Mean weight | `integral_weight` | **Exact** cho phép tính `∫w=(1−p)/λ` | **Proved** | Follows the paper |
| R16 | Corollary 5.1 | `R16Cox.lean`: MGF/profile; `R16CoxCount.lean`: `coxCountLaw_real_zero_mittagLeffler`, `integral_coxHistoryVacancyTest_mittagLeffler`, `coxCountKernel`; `R16SampledPosition.lean`: `ae_tendstoInDistribution_sampledPositionLaw`, `ae_tendstoInDistribution_fullCountAt_sampledPositionLaw` | **Partial:** actual finite-dimensional random-rate Poisson law, mixed/joint ML transforms và almost-sure conditional sampled-count/profile pair convergence đã chứng minh; full spatial Cox process, disappearance-limit identification và actual triple limit còn OPEN | **Proved law-construction and conditional profile components**; phase-5/m7 + phase-6/m5/m8 | Follows actual random intensity/normalized profile; không gọi position sample là last label |
| R17 | Proposition 5.2 | `ActualActivity.lean`: `actual_activity_mean_variance`, `choiceTrajectoryMeasure`, `condExp_pathNext_test`, `integral_pathWindow_test`, `summable_expected_occupancy_choiceTrajectory`; `ActivityLimit.lean`: `activity_mean_variance_of_summable`, `exists_l2_sum_martingale_differences`, `infiniteActivity_eq_of_summable`; `Activity.lean`: `remainingWeight_step_add_count`, `activity_eq_initialWeight_sub_final`, `centered_births_sum_div`; `Variance.lean`: `variance_sum_martingale_differences`, `variance_sum_bernoulli_sub_le`, `variance_sum_bernoulli_sub_const_mul_le` | **Partial:** actual filtered BERW process qua Ionescu–Tulcea, summable expected activity và exact deterministic-window moment block. Chưa normalized empirical profile/probability limit | **Proved infinite-horizon moment bounds and actual filtered-process instantiation**; finite core `smxpx7b5w/m4`, infinite part `smxpyr32y/m1`, actual process `smxq0kvjc/m6`—13 audits for the actual block | Follows actual filtered process and moment/variance block; normalized profile/probability limit còn OPEN |
| R18 | Lemma 5.3 | `R18FullHistory.lean`: `condExp_exp_neg_stepBit`, `condExp_expFuture_le_exp_neg`, `condExp_fullCount_increment_le_exp_neg`, `exists_uniform_R18_increment_bound`; scalar `Tails.lean` | **Partial:** exact scalar bounds, actual full-history conditional increment transform/tower induction và uniform negative-moment bound đã chứng minh; common switched-window coupling, V lower comparison/event identification và final two-sided `P(|L_m|>x)≤Ce^{−θx}` còn OPEN | **Proved actual stochastic prerequisite**; phase-4/m5, 9 audits | Follows conditional-expectation/negative-moment part; không phải full Lemma 5.3 |
| R19 | `eq:mgf`, moments | `theoremA_limitingMGF_cumulants`, `hasDerivAt_deriv_logGammaCorrection_zero`; `R19TailMoments.lean`: `uniformIntegrable_rpow_abs_of_tail`, `tendsto_mgf_of_tendstoInDistribution_of_real_tail` | **Partial:** Gamma-cumulant computation và analytic implication từ eventual R18 tail đã chứng minh; actual R18, actual BERW weak limit, Gamma identification và polynomial-moment/mean-variance assembly còn OPEN | **Proved analytic components**; phase-3/m1 + m8, 14 new audits | Follows proof of Theorem A, nhưng conditional tail/convergence inputs chưa được discharge trên actual process |
| R20 | Bernoulli first step | `R20FirstStep.lean`: `map_initialStep_bernoulliFirstStepMeasure`, `map_extendedLineStatistic`, `integral_exp_mixedFullLimit`, `variance_bernoulliFirstStepMeasure`; `R20MomentsComplete.lean`: `variance_fullLimit`, `variance_mixedFullLimit` | **Partial:** actual path mixture, preparation MGF và exact `Var Z=2/Γ(1+2p)−Γ(1+p)^{-2}`, `Var Z_mix=2p/Γ(1+2p)−(p/Γ(1+p))²` đã chứng minh; full switched CDF/variance asymptotic còn OPEN | **Proved mixture and exact preparation moments**; phase-5/m5 + phase-6/m1 | Follows total variance; one-branch absorption mean/variance limits vẫn needed |
| R21 | `eq:B`, first difference | `B_zero`, `B_rec`, `B_step`; hỗ trợ bởi `one_le_B` | **Exact:** integer recurrence, negative indices và first difference | **Proved** | Follows the paper |
| R22 | Monotone/bounded `B`, `B_∞` | `B_nat_mono`, `B_int_mono`, `B_le_inv_one_sub`, `B_le_inv_one_sub_int`, `tendsto_B_inv_one_sub`; các hệ quả `B_prob_*` | **Exact** với `0≤p<1`, `0<m`; dạng tổng quát `0≤b`, `0<m`, `mb<1` | **Proved**; Ultramath `smxpx7b5w/m6`, coordinator đọc và clean-rebuild lại | Follows the paper, chi tiết hóa phép hội tụ đơn điệu |
| R23 | Lemma 5.1 | `fullMeasure`, `ae_tendsto_prefixCount_div_rpow`, `ae_fullLimit_pos`, `integral_fullLimit_rpow_all`, `exists_prefixRpow_integral_bound`; `FullEmpirical.lean`: `empiricalMeasure`, `ae_tendsto_empiricalMeasure`; `FullMGF.lean`: `integral_exp_fullLimit` | **Exact:** actual full-memory process, positive a.s. normalized ML limit, uniform finite-time real moments, exact limit moments, all-real MGF series và genuine weak convergence trong `FiniteMeasure [0,1]` tới `Z_p p s^{p-1}ds` | **Proved**; phase-3/m3 + phase-4/m2/m4, làn clean rebuilds từng gói — 11 empirical + 13 MGF + 18 core audits | Follows the paper: normalized martingale, higher-order Vitali UI, CDF/atom correction và π-system weak topology |
| R24 | Hai vị trí đầu/cuối | `R24OppositeEnds.lean`: deterministic weights/log rates; `R24TimeRate.lean`: `tendstoInMeasure_time_div_of_universal`, `tendstoInMeasure_newestEndTime_div`, `tendstoInMeasure_oldestEndTime_div` | **Partial:** deterministic opposite-end weights/log rates và conditional universal-time transfer đã chứng minh; actual universal Gumbel premise từ Theorem B còn OPEN, nên final unconditional time rates chưa được ghép | **Proved deterministic and conditional-probability components**; phase-5/m8 + phase-6/m7 | Follows tightness/log rescaling; missing actual universal Gumbel input |
| R25 | Existence/uniqueness của `λ` | `continuous_weight_one`, `strictMono_weight_one`, `tendsto_weight_one_atTop`, `exists_weight_one`, `exists_unique_lambda_integral`, `exists_unique_lambda` | **Exact:** `0<p<1`; cả tồn tại/duy nhất và hai dạng phương trình | **Proved**; Ultramath `smxpx7b5w/m8`, coordinator đọc và clean-rebuild lại | Follows the paper, làm chặt IVT và tính đơn điệu |
| R26 | `eq:approx` | `finite_tilt_gap`, `finite_tilt_gap_const`, `discreteTiltMean_eq_approx`, `cumulativeTilt_relative_eq_approx`, `cumulativeTilt_relative_ratio_eq_approx`, `exists_discrete_root_all_eq_approx` | **Exact** dưới dạng uniform explicit inequalities cho `m≥2`, nghiệm thật của `tiltSum(p/m)` | **Proved**; Ultramath `smxpyr32y/m7`, coordinator clean-build 8 main audits và recompute 153 cases | Follows the integral/convexity argument of the paper |
| R27 | Câu sau `eq:approx` về `λ_m≥log(1/p)` và `1−r` | `one_sub_exp_neg_tiltRoot_div_bounds`, `exists_R27_tiltDecay_bounds`, `R27LowerConst_pos`, `R27UpperConst_pos` | **Exact:** `−log p≤λ_m` và `(-log p)e^{-2/p}/m ≤1−r≤(2/p)/m` cho actual root, với explicit p-only constants | **Proved**; coordinator, focused compile + clean DAG 4 audits | Follows the paper; chỉ dùng `1+x≤e^x` và root bounds |

Tổng cộng **643 axiom records** (642 tên riêng biệt) được liệt kê trong audit; con số này gồm các helper lemmas và không tương ứng với số kết quả của bản thảo. Các gói accepted từ các swarm đã được tích hợp và clean-rebuild trong cùng DAG. Đây là các kết quả và tiền đề có kiểm chứng, không phải lời giải của toàn bộ A/B/C.

## 6. External assumptions

`Berw/External.lean` không khai báo giả định nào. Không có kết quả trích dẫn nào được dùng để đóng một goal. Các nguồn E1–E6 trong `claims.md` chưa được lấy/đối chiếu và không tham gia chứng minh Lean; không có small-case test nào cần thiết cho external assumptions.

| External axioms in Lean | Dùng bởi | Kết quả `#print axioms` |
|---|---|---|
| 0 | Không có | Chỉ `propext`, `Classical.choice`, `Quot.sound` cho cả 643 axiom records được audit |

## 7. Commands và versions

- Lean `4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).
- Mathlib: checkout đã build tại `/opt/mathlib` qua `LEAN_PATH`; toolchain `leanprover/lean4:v4.33.1`. Checkout không có `.git` hoặc revision metadata cho root package, nên **revision Mathlib hiện tại chưa xác định**; không lấy revision từ tài liệu offline cũ hơn.
- Python `3.12.14`, SymPy `1.14.0`, mpmath `1.3.0`.
- Clean build + audit: `cd reproductions/berw-absorption/lean && ./check.sh` — **exit 0**.
- Reproduction: `cd reproductions/berw-absorption/repro && ./check.sh` — **exit 0**.
- Full build log: `lean/check.log`; axiom records: `lean/audit.txt`; numerical outputs: `repro/check_recurrences.txt`, `repro/check_explicit.txt`.

Script xóa và tạo lại chỉ `lean/.build`, compile từng module theo thứ tự, chạy `Berw/Audit.lean`, rồi quét các token proof placeholder bị cấm. Tất cả lệnh build/audit đều trả về 0.

## 8. Chưa làm

- Chưa formal hóa đủ R1 (Theorem A), R3 (Theorem B), R6 (global budget/product), R12 và R16–R20 (full assemblies), R24 (stochastic time rates). **Không có A/B/C nào được tuyên bố đã chứng minh toàn phần**. R10 và R23 đã đóng; còn actual R18, Cox/PPP/vague convergence và các moment/law assemblies.
- Chưa xác nhận E1–E6 với ấn bản gốc vì các kết quả Lean hiện tại không dùng chúng; không có phát biểu nào về tính đúng đắn của các citation này.
- Chưa chạy bất kỳ code nào của tác giả; chỉ chạy code mới viết trong `repro/`.
- Các submissions được viết bởi thành viên Ultramath (`moonshotai/kimi-k3.1-pro`); coordinator đọc source, đối chiếu bản thảo, clean-rebuild riêng và kiểm tra axiom outputs trước khi chấp nhận. Bảy gói phase-3 đã accepted gồm actual global absorption, filtered activity, full R7, full R5, Gamma cumulants, actual canonical paths và analytic R19. Không có reviewer người độc lập.
- Các checkpoint Lean được đưa lên repo `ngocngophuoc/ngocngophuoc.github.io`, nhánh `main`, giữ nguyên website và history có sẵn. Chỉ những bản đã build/audit mới được commit/push; không sử dụng mật khẩu, token hay SSH key.
