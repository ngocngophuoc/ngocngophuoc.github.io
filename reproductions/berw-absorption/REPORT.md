# Báo cáo kiểm tra Lean — *Absorption times and late families in Bernoulli elephant random walks*

**Nguồn:** tệp TeX người dùng cung cấp, SHA-256 `67795ce69f1f764b5e47f6ccbee19747ab291d4bbdc9c216bf0ca35efd5ba0ef`, nhận ngày 2026-12-16. Tác giả để trống trong tệp; không có số phiên bản.

> **Trạng thái:** ít nhất **25** kết quả trọng yếu được lập danh mục (inventory một phần); **10** được hình thức hóa toàn bộ hoặc một phần; **6** được chứng minh đúng như khẳng định đã chọn trong bản thảo (**0** từ giả định ngoài, **6** theo chứng minh của bản thảo); **0** bị bác bỏ; **4** chỉ được chứng minh ở dạng thu hẹp/tiền đề; **0** được hình thức hóa nhưng bỏ dở bằng `sorry`. Issues: **0 fatal, 0 major, 0 minor confirmed, 0 suspected**. Reproduction: **2/2** nhóm kiểm tra đạt. **Các định lý chính A, B, C chưa được chứng minh trong Lean.**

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

Phần Lean hiện tại đi theo đúng chiến lược của Lemma 3.1: định nghĩa `B` bằng strong recursion, chứng minh first difference, viết `Φ=H_{n−j}/H_n`, kiểm tra first-update equation rồi chứng minh tính duy nhất. Phần của Lemma 3.2 mới được formal hóa là bước bất đẳng thức đại số trong chứng minh, chưa phải telescoping expectation.

## 3. Issues

Không có lỗi toán học được xác nhận trong phạm vi đã kiểm tra. Bảng issue rỗng; xem `issues.md` cho phạm vi và giới hạn của việc rà soát. Việc Lean yêu cầu giả thiết mẫu `H_n(z)≠0` được giải quyết bằng chính cận `B_n≥1`, `0≤z≤1`; đây không phải lỗi của bản thảo.

## 4. Reproduction

| Nhóm | Phương pháp và bằng chứng | Expected / tolerance | Observed | Kết luận |
|---|---|---|---|---|
| Recurrence và product bound | `repro/check_recurrences.py`; bảng output `.txt`; tính lại độc lập bằng `Fraction` | Mọi equality chính xác; tolerance `0`; mọi inequality đúng | **1,614** checks đạt: `m=1..4`, ba giá trị `p`, `n=0..8`, `j=0..m`, bốn giá trị `z` | Agree trên miền hữu hạn đã khai báo |
| Ví dụ `p=1/2` và weights | `repro/check_explicit.py`; SymPy + mpmath 50 digits | Moment bậc `0..30` trùng symbolic; sai số quadrature `<1e−30`; `w(1)=1` sai số `<1e−40` | Tất cả đạt; `λ=1.25643120862616967698…`, `C_p=0.42191678282618506211…` | Agree cho các biểu thức đã so sánh |

Giá trị `C_p` trên là kết quả tính lại độc lập, không phải một số in sẵn trong bản thảo. Quadrature không được xem là chứng minh interval arithmetic.

## 5. Trạng thái Lean

“Exact” nghĩa là khẳng định có phạm vi hẹp đã chọn khớp nguồn. “Modified” nghĩa là chỉ nội dung đại số được formal hóa; không được đọc là toàn bộ kết quả xác suất đã được chứng minh.

| ID | Nhãn nguồn | Tên Lean | Fidelity | Proof status | Proof fidelity |
|---|---|---|---|---|---|
| R1 | Theorem A | — | Not formalized: cần full probability/topology stack | Not proved | n/a |
| R2 | Explicit `p=1/2` | — | Chỉ reproduction bằng SymPy/mpmath | Not proved in Lean | n/a |
| R3 | Theorem B | — | Not formalized | Not proved | n/a |
| R4 | Lemma 3.1 | `B_rec`, `Phi_eq_H_div`, `Phi_recursion`, `generatingFunction_eq_Phi`, `Phi_geometric_decomposition`, `Phi_at_zero` | **Modified:** recurrence và closed form chính xác; chưa formal hóa random branching process/probability space | **Proved algebraic formulation**, không dùng giả định ngoài | Follows the paper |
| R5 | Lemma 3.2 | `one_add_sum_le_prod`, `one_sub_sum_le_prod_inv`, `prod_inv_le_one_sub_sum_add_sq`, `comparison_product_bounds` | **Modified:** chỉ bất đẳng thức tích; chưa formal hóa `F_s`, conditional expectation, `E U_s²` | **Proved algebraic formulation** | Follows the paper |
| R6 | `eq:first`, `eq:second` | — | Not formalized | Not proved | n/a |
| R7 | Lemma 4.1 | — | Not formalized | Not proved | n/a |
| R8 | Proposition 4.2 | — | Not formalized | Not proved | n/a |
| R9 | `eq:global` | — | Not formalized | Not proved | n/a |
| R10 | Proposition 4.3 | — | Not formalized | Not proved | n/a |
| R11 | Theorem C | `Thresholds.lean`: `selectionSurvival_real`, `firstSelectedThreshold_survival_real`, `jointSelectionSurvival_real`, `continuous_laplaceInner`, `integral_expNeg_firstSelectedThreshold`, `variance_weighted_expNeg_firstSelectedThreshold_le` | **Partial — exactly Step 1:** eq:select, min selected `+∞`, finite joint labels, bounded-continuous inner integral và variance; chưa R10/PPP/vague/highest-point law | **Proved Step-1 prerequisites**; Ultramath `smxpx7b5w/m1`, coordinator rebuild 14 audits | Follows Step 1; Steps 2–3 còn OPEN |
| R12 | Corollary 2.1 | — | Not formalized | Not proved | n/a |
| R13 | Gamma recurrence | `initialH_succ`, `initialH_zero_order`, `initialH_one_order` | **Exact**, với `k≥1`, `t>−1` | **Proved** | Follows the paper |
| R14 | Weight identities | `integral_exp_mul`, `weight_zero`, `weight_eq_closed_form`, `weight_one` | **Exact**, giả định `λ≠0` và root equation | **Proved** | Follows the paper |
| R15 | Mean weight | `integral_weight` | **Exact** cho phép tính `∫w=(1−p)/λ` | **Proved** | Follows the paper |
| R16 | Corollary 5.1 | — | Not formalized | Not proved | n/a |
| R17 | Proposition 5.2 | — | Not formalized | Not proved | n/a |
| R18 | Lemma 5.3 | — | Not formalized | Not proved | n/a |
| R19 | `eq:mgf`, moments | — | Not formalized | Not proved | n/a |
| R20 | Bernoulli first step | — | Not formalized | Not proved | n/a |
| R21 | `eq:B`, first difference | `B_zero`, `B_rec`, `B_step`; hỗ trợ bởi `one_le_B` | **Exact:** integer recurrence, negative indices và first difference | **Proved** | Follows the paper |
| R22 | Monotone/bounded `B`, `B_∞` | `B_nat_mono`, `B_int_mono`, `B_le_inv_one_sub`, `B_le_inv_one_sub_int`, `tendsto_B_inv_one_sub`; các hệ quả `B_prob_*` | **Exact** với `0≤p<1`, `0<m`; dạng tổng quát `0≤b`, `0<m`, `mb<1` | **Proved**; Ultramath `smxpx7b5w/m6`, coordinator đọc và clean-rebuild lại | Follows the paper, chi tiết hóa phép hội tụ đơn điệu |
| R23 | Lemma 5.1 | `initialMean_succ`, `eq_initialMean_of_recurrence`, `tendsto_initialH_div_rpow`, `tendsto_initialMean_div_rpow`, `exists_initialMean_div_rpow_bounds`, hai recurrence bridges; chi tiết `GammaRatio.lean` | **Partial:** đúng (5.2), recurrence và Gamma-ratio asymptotic/bounds toàn miền `t>−1`; chưa có stochastic process/martingale/UI/profile | **Proved analytic prerequisites**; Ultramath `smxpx7b5w/m7`, coordinator đọc và rebuild 21 audits | Follows deterministic parts of the paper; full R23 remains open |
| R24 | Hai vị trí đầu/cuối | — | Not formalized | Not proved | n/a |
| R25 | Existence/uniqueness của `λ` | `continuous_weight_one`, `strictMono_weight_one`, `tendsto_weight_one_atTop`, `exists_weight_one`, `exists_unique_lambda_integral`, `exists_unique_lambda` | **Exact:** `0<p<1`; cả tồn tại/duy nhất và hai dạng phương trình | **Proved**; Ultramath `smxpx7b5w/m8`, coordinator đọc và clean-rebuild lại | Follows the paper, làm chặt IVT và tính đơn điệu |

Tổng cộng **87 định lý Lean** được liệt kê trong audit; con số này gồm các helper lemmas và không tương ứng với 87 kết quả của bản thảo. R22/R25 là hai kết quả được chấp nhận rồi tích hợp từ swarm Ultramath; các phần còn đang chạy chưa được tính là completed.

## 6. External assumptions

`Berw/External.lean` không khai báo giả định nào. Không có kết quả trích dẫn nào được dùng để đóng một goal. Các nguồn E1–E6 trong `claims.md` chưa được lấy/đối chiếu và không tham gia chứng minh Lean; không có small-case test nào cần thiết cho external assumptions.

| External axioms in Lean | Dùng bởi | Kết quả `#print axioms` |
|---|---|---|
| 0 | Không có | Chỉ `propext`, `Classical.choice`, `Quot.sound` cho cả 87 tên được audit |

## 7. Commands và versions

- Lean `4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).
- Mathlib: checkout đã build tại `/opt/mathlib` qua `LEAN_PATH`; toolchain `leanprover/lean4:v4.33.1`. Checkout không có `.git` hoặc revision metadata cho root package, nên **revision Mathlib hiện tại chưa xác định**; không lấy revision từ tài liệu offline cũ hơn.
- Python `3.12.14`, SymPy `1.14.0`, mpmath `1.3.0`.
- Clean build + audit: `cd reproductions/berw-absorption/lean && ./check.sh` — **exit 0**.
- Reproduction: `cd reproductions/berw-absorption/repro && ./check.sh` — **exit 0**.
- Full build log: `lean/check.log`; axiom records: `lean/audit.txt`; numerical outputs: `repro/check_recurrences.txt`, `repro/check_explicit.txt`.

Script xóa và tạo lại chỉ `lean/.build`, compile từng module theo thứ tự, chạy `Berw/Audit.lean`, rồi quét các token proof placeholder bị cấm. Tất cả lệnh build/audit đều trả về 0.

## 8. Chưa làm

- Chưa formal hóa R1–R3, R6–R12, R16–R20, R23–R24; đặc biệt **không có phần nào của A/B/C được tuyên bố đã chứng minh** chỉ từ các tiền đề hiện tại. Cần xây dựng probability process, conditional expectation, renewal/mixing estimates, asymptotic analysis, point-process topology và moment convergence.
- Chưa xác nhận E1–E6 với ấn bản gốc vì các kết quả Lean hiện tại không dùng chúng; không có phát biểu nào về tính đúng đắn của các citation này.
- Chưa chạy bất kỳ code nào của tác giả; chỉ chạy code mới viết trong `repro/`.
- R22 được viết bởi thành viên `m6` của Ultramath `smxpx7b5w` (`moonshotai/kimi-k3.1-pro`) và R25 bởi `m8`; coordinator đọc source, so với bản thảo, clean-rebuild riêng và đọc axiom output trước khi chấp nhận. Các hướng khác vẫn đang chạy, không được ghi nhận như đã review. Không có reviewer người độc lập.
- Phiên bản Lean cũ đã đưa lên repo `ngocngophuoc/ngocngophuoc.github.io`, nhánh `main`, commit hợp nhất `a3da637ccabe657af440df671eac3251ecf7949e`. Các bổ sung A/B/C/dependencies mới sẽ chỉ được push sau khi đã build/audit. Không sử dụng mật khẩu, token hay SSH key.
