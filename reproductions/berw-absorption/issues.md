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

- `Berw/Thresholds.lean` (m1, cùng swarm): coordinator đã soát min-top, strict tail inequalities, finite independence/unit atom và variance_sum_pi; fresh-build 14 audits. Đổi một header “Equation (5.2)” thành tên chính xác `eq:select`; không thay đổi chứng minh hay phát biểu. Integrated audit hiện có 87 records, exit 0.
