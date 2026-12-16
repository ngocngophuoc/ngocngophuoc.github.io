# Phase 2 — các khoảng trống còn lại sau integration

## Nền đã được Lean kiểm tra (159 records / 158 names)

- `Berw.Window` (finite labelled PMF), `Berw.FamilyMoments`, `Berw.ConditionalComparison`, `Berw.PolynomialComparison`;
- `Berw.RenewalKernel` với Steps 1/3 và finite residual stationary law;
- `Berw.Thresholds` (R11 Step 1);
- `Berw.Activity`, `Berw.Variance`, `Berw.Tails` (finite prerequisites R17/R18);
- `Berw.MittagLeffler`, `Berw.GammaRatio`, `Berw.Bounded`, `Berw.Lambda`.

## Các khoảng trống bắt buộc, không được giấu bằng assumptions

1. Dựng full observation-time PGF và conditional products từ actual labelled family trajectories để discharge premises của R5 và raw second-moment R6.
2. Chứng minh residual matrix-power identification và m-step minorization/total-variation contraction cho renewal sequence.
3. Chứng minh `lambda_m→lambda`, `mu_m→mu`, cumulative tilted mass→`w(j/m)` theo các error bounds của `eq:approx`; suy ra full `Dupper/Dsharp`.
4. Chứng minh uniform dependence/product estimates R8–R10 rồi ghép Theorem B, bao gồm conditional-mixing ở random `V`.
5. Đặc trưng hóa weights cho `Q_m`, chứng minh Taylor second-order exp bound `|Eexp(-Q)-exp(-EQ)|≤Var(Q)/2`; tiếp tục R11 Steps 2–3 với vague/PPP/highest-point law.
6. Dựng actual stopping-absorption activity trên Window martingale, chứng minh giới hạn stopped và finite/infinite variance bằng `Variance.lean`.
7. Hoàn thành full-memory process/Gamma moments/UI/profile limit R23, không gán thành nguồn trích dẫn nếu đó là bước bản thảo tự chứng minh.
8. R16–R20 và assembly các moment của Theorem A, sau khi R3/R11 đã xong.

Mọi module phải compile cùng namespace hiện tại (Lean 4.33.1). Không thay phát biểu chính bằng phiên bản yếu hơn. Nếu không hoàn thành, báo cáo exact missing theorem/counterexample thay vì đưa giả định mới vào `External.lean`.

## Tiến độ đã tích hợp sau phase 2 (m7, m1)

- **R26 / `eq:approx` hoàn tất:** `Berw/Approximations.lean` với actual discrete roots, 8 main audits và 153 numerical checks. R27 và residual Power/mixing vẫn OPEN.
- **R17 infinite moment block:** `Berw/InfiniteActivity.lean` và `Berw/ActivityLimit.lean`; mean/bound đã chứng minh dưới conditional means + summable expected activity. Hai việc còn lại là exact filtered trajectory và `hAsum` của R6.
- Root audit hiện có **178 records/177 tên riêng biệt**. Mọi hạng mục 1–8 chưa giải quyết khác vẫn OPEN; không ghép rời rạc thành A/B/C.
