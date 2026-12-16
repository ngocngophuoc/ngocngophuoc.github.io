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
