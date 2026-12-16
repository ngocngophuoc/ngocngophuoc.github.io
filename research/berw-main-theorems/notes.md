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
