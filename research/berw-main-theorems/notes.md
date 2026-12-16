# Ghi chú tiến độ

Mục tiêu chỉ được coi là xong khi cả ba phát biểu A/B/C trong `problem.md` được hình thức hóa sát nguồn, chứng minh bằng Lean mà không giả định thêm ở các bước thuộc lập luận của bản thảo, và audit không có `sorry`/custom axiom. Một phát biểu dùng nguồn ngoài đúng cách phải ghi rõ nguồn và đối chiếu nó.

1. R25 (`exists_unique_lambda_integral`, `exists_unique_lambda`) được m8 của Ultramath `smxpx7b5w` chứng minh. Coordinator đã đọc toàn bộ `Berw/Lambda.lean` và rerun private clean build + 10 axiom audits (`log` trong `.scratch/berw-abc/m8-judge-check.log`). Module đã tích hợp tại `reproductions/berw-absorption/lean/Berw/Lambda.lean`. Đây chỉ là tiền đề R25, không phải A/B/C.

2. R22 (`B_prob_mono`, `B_prob_le_inv_one_sub`, `tendsto_B_prob_inv_one_sub` và các dạng tổng quát) được m6 của cùng swarm chứng minh. Coordinator đã đọc chứng minh và rerun 9 axiom audits (`log` trong `.scratch/berw-abc/m6-judge-check.log`). Module đã tích hợp tại `reproductions/berw-absorption/lean/Berw/Bounded.lean`. Đây chỉ là tiền đề R22, không phải A/B/C.

3. Trước campaign: kernel R21/R4/R5/R13/R14/R15 đã build sạch và 1,614 phép kiểm tra hữu tỷ chính xác đã chạy (`reproductions/berw-absorption/repro`). Sau tích hợp R22/R25, `./check.sh` exit 0 với 36 tên định lý/helper, tất cả chỉ có `propext`, `Classical.choice`, `Quot.sound`. Không có A/B/C được chứng minh từ các tiền đề này.

4. Các khoảng trống chính còn lại: mô hình xác suất đúng cho window Markov dynamics; toàn bộ R6–R12 (Theorem B/C); full-history profile R23, activity/tails/moments R16–R20; và việc ghép chúng thành R1. Swarm đang phân công tám hướng riêng. Coordinator giữ statement fidelity và integration; không sử dụng theorem «verified» chỉ vì có phát biểu `def`.
