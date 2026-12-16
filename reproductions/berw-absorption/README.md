# BERW absorption — Lean core và báo cáo kiểm tra

Đây là bản Lean/Mathlib **một phần nhưng build sạch** cho bản thảo *Absorption times and late families in Bernoulli elephant random walks*.

## Điều hướng

- **Báo cáo và phạm vi:** [`REPORT.md`](REPORT.md)
- **Danh mục 25 kết quả:** [`claims.md`](claims.md)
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

Exit code `0` của `check.sh` đồng nghĩa: clean rebuild thành công, audit `#print axioms` chạy được cho 87 định lý/helper, và không có `sorry`/`admit`/`native_decide`/tiên đề riêng trong Lean source. Trong giai đoạn campaign, lệnh này xếp hàng qua `flock` dùng chung để tránh quá tải 4 CPU.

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
| `Berw/Audit.lean` | `#print axioms` cho mọi kết quả được report |

## Giới hạn quan trọng

Ba định lý chính A/B/C và phần lớn lập luận xác suất **chưa** được formal hóa. Lemma 3.1–3.2 mới được chứng minh ở phần nội dung đại số nêu chi tiết trong báo cáo; R22 và R25 là hai tiền đề đã hoàn tất; R23 mới có các tiền đề giải tích, cửa sổ mới có một-step probability kernel, và Theorem C mới có Step 1 (random thresholds). Một swarm Ultramath đang khảo sát các phần xác suất/renewal/point-process còn lại. Không được diễn giải build thành công là xác minh toàn bộ bản thảo.

Phiên bản cũ đã được push lên `ngocngophuoc/ngocngophuoc.github.io`, nhánh `main`, commit hợp nhất `a3da637ccabe657af440df671eac3251ecf7949e`. Các bổ sung sau phải chờ integration và audit mới được push.
