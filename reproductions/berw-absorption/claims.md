# Danh mục kết quả và kết quả trích dẫn

Đây là **danh mục một phần có kiểm soát**: gồm mọi định lý/lemma/proposition/corollary được đánh số và các khẳng định không đánh số trực tiếp liên quan đến phần Lean hiện tại. Các phép biến đổi đại số trung gian khác chưa được tách thành ID riêng. Nguồn đối chiếu là bản TeX giữ nguyên trong `source/`.

## Kết quả của bản thảo

| ID | Vị trí | Phát biểu (tóm tắt sát nguồn) | Chứng minh | Phụ thuộc | Vai trò |
|---|---|---|---|---|---|
| R1 | Theorem A, `thm:full` | Giới hạn có điều kiện Gumbel–Mittag–Leffler, giới hạn joint, hội tụ mọi moment đa thức; kỳ vọng và phương sai của `τ_m`. | given | R3, R11, R16–R19, R23 | main |
| R2 | §1, “An explicit case” | Khi `p=1/2`, hàm phân phối giới hạn bằng tích phân Gaussian và bằng `exp(q²) erfc(q)`. | given | R1, R23 | remark |
| R3 | Theorem B, `thm:window` | Sai số đều giữa PGF của `(K_n,A_n)` và công thức Poisson–geometric; hệ quả `λT/m−log(κV)⇒G`. | given | R4–R10 | main |
| R4 | Lemma 3.1, `lem:geometric` | Công thức đóng `Φ_n(j,z)`, đệ quy sau bước đầu, mean `D`, xác suất nonempty `D/B`, dạng geometric có điều kiện. | given | R21 | step |
| R5 | Lemma 3.2, `lem:comparison` | Hai phía định giá chênh lệch giữa tích PGF độc lập và PGF các họ thực bởi tổng `E U_s²`. | given | R4 | step |
| R6 | §3.2, `eq:first`, `eq:second` | Công thức first moment, tổng expected counts và chặn second moment. | given | R4, R5 | step |
| R7 | Lemma 4.1, `lem:renewal` | Chặn hai phía `D_n(j)` và tiệm cận đều của `1−Φ_n(j,z)`. | given | R21 | step |
| R8 | Proposition 4.2, `prop:deadlines` | Chặn dependence error theo `V,r,h,H,m`. | given | R5–R7 | step |
| R9 | §4.2, `eq:global` | Hai chặn global cho `P(T≤n)` và `P(T>n)`. | given | R4–R7 | step |
| R10 | Proposition 4.3, `prop:product` | Tiệm cận tích PGF tại các observation times khác nhau. | given | R7, R8 | step |
| R11 | Theorem C, `thm:points` | Giới hạn PPP của disappearance times có đánh dấu vị trí; joint law của nhãn cuối và thời gian absorption. | given | R10 | main |
| R12 | Corollary 2.1, `cor:mixed` | Phiên bản cửa sổ ngẫu nhiên của Theorem B với joint limit `(W,G+log(κW))`. | given | R3 | step |
| R13 | Chứng minh Lemma 5.1, trước `eq:gamma` | Với `h_t(k)=Γ(k+t)/Γ(k)`, có `h_t(k+1)=(1+t/k)h_t(k)`. | given | — | step |
| R14 | §1, `eq:lambda`, `eq:weight` | Công thức tích phân của `w`, `w(0)=0`, và `w(1)=1` từ `p(e^λ−1)=λ`. | given | R25 | step |
| R15 | §2, “The effect of location”, phép tính đầu | `∫₀¹w(s)ds=(1−p)/λ`. | given | R14 | remark |
| R16 | Corollary 5.1, `cor:cox` | Conditional PPP/Cox limit và joint limit `(S_m/m^p,I_m/m,L_m)`. | given | R11, R14, R23 | main |
| R17 | Proposition 5.2, `prop:activity` | Mean và chặn variance của `N`; giới hạn `S_∞^(m)/m^p`. | given | R6, R23 | step |
| R18 | Lemma 5.3, `lem:tails` | Chặn đuôi exponential đều `P(|L_m|>x)≤Ce^{−θx}`. | given | R9, R23 | step |
| R19 | Chứng minh Theorem A, `eq:mgf` | MGF giới hạn và hai đạo hàm log tại 0; suy ra `eq:mean`, `eq:var`. | given | R1, R18, R23 | step |
| R20 | §5, “A Bernoulli first step” | Atom `1−p` tại `−∞` và phương sai bậc `m²(log m)²`. | given | R1, R19 | remark |
| R21 | §3.1, `eq:B` và câu ngay sau | `B₀=1`, recurrence trên ℤ với `B_n=0` khi `n<0`, và `B_{n+1}−B_n=bD_n(m)`. | given | — | step |
| R22 | §3.1, giữa `eq:B` và Lemma 3.1 | `B_n` tăng, bị chặn bởi `(1−p)^{-1}`, và `B_∞=(1−p)^{-1}`. | sketched | R21 | step |
| R23 | Lemma 5.1, `lem:initial` | A.s. limit `Z_p`, mọi moment thực bậc `t>−1`, và weak limit của empirical profile. | given | R13; E1–E3 chỉ nêu nguồn kết quả đã biết | step |
| R24 | §2, “The effect of location”, ví dụ hai đầu | Với `k=⌊m^ρ⌋`, hai giới hạn của `T/(m log m)` là `ρ/λ` và `(2ρ−1)/λ`. | given | R3, R14 | remark |
| R25 | §1, `eq:lambda` | Tồn tại duy nhất `λ>0` thỏa `p∫₀¹e^{λu}du=1`, tương đương `p(e^λ−1)=λ`. | sketched | — | step |

## Chiến lược các chứng minh chính

- **R3:** làm mỏng nhãn bằng các biến ngẫu nhiên `ζ_i`, áp dụng tiệm cận tích PGF (R10), rồi khử phương sai của tổng mũ ngẫu nhiên.
- **R11:** tính Laplace functional qua một ngưỡng ngẫu nhiên cho mỗi nhãn; mở rộng test functions, chứng minh tightness vague, rồi lấy điểm cao nhất của Poisson process.
- **R1:** dùng profile full-memory (R23) làm cửa sổ ngẫu nhiên, áp dụng R3/R11/R16, thêm activity (R17), exponential tails (R18) để nâng hội tụ luật lên hội tụ moment.

## Kết quả trích dẫn/nêu tên

Các mục dưới đây **không** được dùng làm giả định trong các định lý Lean hiện tại. Vì chưa lấy và đối chiếu ấn bản gốc, không mục nào được đánh dấu “checked against source”.

| ID | Nguồn như bản thảo ghi | Kết quả được nêu/dùng | Nơi dùng | Trạng thái nguồn |
|---|---|---|---|---|
| E1 | Gut–Stadtmüller, Theorem 2.2(i), DOI `10.1007/s10959-026-01517-1` | A.s. Mittag–Leffler limit conditional on an initial one. | R23 và phần liên hệ earlier work | Chưa lấy nguồn; không dùng trong Lean |
| E2 | Miyazaki–Takei, Corollary 2.2 và (2.6), DOI `10.1007/s10955-020-02590-4` | Cùng full-memory limit cho minimal walk. | R23 | Chưa lấy nguồn; không dùng trong Lean |
| E3 | Bercu, Lemma 2.1, DOI `10.1007/s10955-022-02980-w` | Cùng limit cho số moves trong ERW with stops. | R23 | Chưa lấy nguồn; không dùng trong Lean |
| E4 | Jagers–Klebaner–Sagitov, PNAS 104 (2007), DOI `10.1073/pnas.0610816104` | Survival asymptotic dẫn tới Gumbel cho independent subcritical branching families. | Chỉ heuristic “Why a Gumbel law appears” | Chưa lấy nguồn; không dùng trong Lean |
| E5 | Lindo–Sagitov (2018), DOI `10.1080/17442508.2017.1357722` | Linear-fractional branching populations. | Chỉ tham khảo nền cho R4 | Chưa lấy nguồn; không dùng trong Lean |
| E6 | Lambert, Proposition 5.6, DOI `10.1214/09-AOP485` | Continuous-time counterpart của tỷ số tại `z=0`. | Chỉ so sánh sau R4 | Chưa lấy nguồn; không dùng trong Lean |
| R26 | §4.1, `eq:approx` | Các chặn định lượng `0≤λ−λ_m≤C/m`, `|μ_m−μ|≤C/m`, và relative error của cumulative tilted mass so với `w(j/m)`, m≥2. | given (by right-integral and convexity) | R21, R25 | step |
| R27 | §4.1, câu sau `eq:approx` | `λ_m≥log(1/p)`, nên `1−r=e^{0}−e^{−λ_m/m}` bị chặn trên/dưới bởi hằng số dương nhân `1/m`. | sketched | R26 | step |
