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

Exit code `0` của `check.sh` đồng nghĩa: clean rebuild thành công, audit `#print axioms` chạy được cho 17 định lý, và không có `sorry`/`admit`/`native_decide`/tiên đề riêng trong Lean source.

## Các module Lean

| Module | Nội dung |
|---|---|
| `Berw/Defs.lean` | `B` trên ℤ, negative indices, `D`, `H`, `Φ` |
| `Berw/Recurrence.lean` | `B` recurrence, first difference, `1≤B_n`, `1≤H_n` |
| `Berw/Geometric.lean` | First-update recursion, uniqueness, mixture/geometric form |
| `Berw/Comparison.lean` | Hai phía bất đẳng thức tích hữu hạn |
| `Berw/Weights.lean` | `w`, `μ`, `κ`, `w(1)=1`, `∫w=(1−p)/λ` |
| `Berw/Initial.lean` | Gamma recurrence `h_t(k+1)=(1+t/k)h_t(k)` |
| `Berw/Audit.lean` | `#print axioms` cho mọi kết quả được report |

## Giới hạn quan trọng

Ba định lý chính A/B/C và phần lớn lập luận xác suất **chưa** được formal hóa. Lemma 3.1–3.2 mới được chứng minh ở phần nội dung đại số nêu chi tiết trong báo cáo. Không được diễn giải build thành công là xác minh toàn bộ bản thảo.

Ở thời điểm báo cáo, mã chưa được đẩy lên GitHub vì project chưa kết nối repository trong GitHub settings.
