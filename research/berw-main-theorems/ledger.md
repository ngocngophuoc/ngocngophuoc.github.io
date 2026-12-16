1. OPEN [goal]: Chứng minh đầy đủ và sát nguồn bằng Lean Theorems A (R1), B (R3) và C (R11), gồm mọi bước của bản thảo, không giấu giả định — problem.md
2. PROVED: R25: tồn tại duy nhất nghiệm dương của phương trình chuẩn hóa lambda_p; không thêm giả thiết — ultramath:smxpx7b5w/m8
3. CHECK #2 [model]: PASS coordinator đã đọc soát monotonicity, IVT, cận 2/p và hai dạng tích phân/đại số — notes.md#1
4. CHECK #2 [lean]: PASS private clean rebuild exit 0, 10 axiom records chỉ ba tiên đề chuẩn — notes.md#1
5. PROVED: R22: B_n tăng, bị chặn bởi (1-p)⁻¹ và hội tụ tới giá trị đó trong miền subcritical — ultramath:smxpx7b5w/m6
6. CHECK #5 [model]: PASS coordinator đã soát induction, prefix monotonicity, bounded integer convergence và recurrence limit — notes.md#2
7. CHECK #5 [lean]: PASS private clean rebuild exit 0, 9 axiom records chỉ ba tiên đề chuẩn; integrated audit 36 tên — notes.md#2
8. PROVED: Phần giải tích của R23: (5.2), normalized recurrence và Gamma-ratio asymptotic/bounds, không bao hàm stochastic limit/UI/profile — ultramath:smxpx7b5w/m7
9. CHECK #8 [model]: PASS coordinator đọc ba miền t, GammaSeq identity và global initial bounds; full stochastic R23 còn OPEN — notes.md#5
10. CHECK #8 [lean]: PASS rebuild Initial từ source rồi cả hai module; 21 audits chỉ ba tiên đề chuẩn — notes.md#5
11. PROVED: Mô hình finite-window PMF/Markov kernel sát Section 2 và one-step expectation; không phải giới hạn nhiều bước — ultramath:smxpx7b5w/m3
12. CHECK #11 [model]: PASS kiểm tra chọn slot trước, xóa oldest sau, mass theo occupancy, no-resurrection và expectation balance — notes.md#6
13. CHECK #11 [lean]: PASS fresh private Window build và 16 axiom audits; integrated 73 audits exit 0 — notes.md#6
- checkpoint after #13: progress
14. PROVED: R11 Step 1: finite independent threshold selections, min-top, eq:select, joint survival, expectation identity và variance bounds — ultramath:smxpx7b5w/m1
15. CHECK #14 [model]: PASS coordinator đọc empty-selection top, strict inequalities, true independence và integrable cutoff; chỉ Step 1 — notes.md#8
16. CHECK #14 [lean]: PASS fresh private rebuild và 14 axiom audits; integrated 87 records exit 0 — notes.md#8
- checkpoint after #16: progress
17. PROVED: R5/R6 mechanism: recurrence and polynomial moments, conditional expectation/product comparison; chưa concrete BERW history/PGF instantiation — ultramath:smxpx7b5w/m5
18. CHECK #17 [model]: PASS recurrence uniqueness, PGF double-root comparison và condExp telescoping đã được đọc; concrete instantiation còn OPEN — notes.md#9
19. CHECK #17 [lean]: PASS fresh private build và 24 axiom audits chỉ ba tiên đề chuẩn; sau dedup cũng build chung — notes.md#9
20. PROVED: R7 finite renewal/residual kernel: tilt, recursion, bounds, stationary law, tilted sums; chưa mixing/contraction/full asymptotics — ultramath:smxpx7b5w/m2
21. CHECK #20 [model]: PASS direct audit of roots, min recurrence, induction bounds và stationary balance; full R7 chưa chứng minh — notes.md#10
22. CHECK #20 [lean]: PASS full private dependency rebuild và 28 axiom audits; sau dedup integrated build cũng đạt — notes.md#10
23. PROVED: R17/R18 finite prerequisites: activity paths, conditional variance bounds và scalar tail estimates; chưa stopped/profile-uniform results — ultramath:smxpx7b5w/m4
24. CHECK #23 [model]: PASS kiểm tra shift potential, martingale conditional centering, Bernoulli L² và scalar bounds; không gọi là Theorem A — notes.md#11
25. CHECK #23 [lean]: PASS fresh-private build và 20 axiom audits; sau binary-window renaming integrated audit đạt 159 records — notes.md#11
- checkpoint after #25: progress
26. PROVED: R26: full quantitative eq:approx với actual discrete roots, mu_m và cumulative tilt ratio bounds đúng range của nguồn — ultramath:smxpyr32y/m7
27. CHECK #26 [model]: PASS coordinator đọc right-mesh/convexity, actual discrete root, ratio denominator dương và các explicit constants — notes.md#13
28. CHECK #26 [lean]: PASS clean private build và 8 main axiom records; sót phần mixing/R7, không thêm giả thiết — notes.md#13
29. CHECK #26 [compute]: PASS 153 inequality checks tại p=1/4,1/2,4/5 và m=2,3,10, tolerance <1e-25; chỉ kiểm tra hữu hạn bổ trợ — notes.md#13
30. PROVED: R17 infinite-horizon moment block dưới conditional birth means và summable expected activity; chưa trajectory/profile instantiation — ultramath:smxpyr32y/m1
31. CHECK #30 [model]: PASS L² limit identification, dấu boundary R_n−R0, mean/variance scaling; hai giả thiết instantiation còn OPEN — notes.md#14
32. CHECK #30 [lean]: PASS clean private build và 11 axiom audits chỉ ba tiên đề chuẩn; không thay thế A/B/C — notes.md#14
- checkpoint after #32: progress
