#!/usr/bin/env python3
"""Bounded numerical checks of the proved eq:approx inequalities.

Expected before calculation: all non-strict inequalities below hold exactly,
up to numerical error < 1e-25. The lambda-lambda_m sign is checked with 1e-30.
The bounded cases p=1/4,1/2,4/5 and m=2,3,10 are reproduction evidence, not
proof of the universal assertion (which is separately checked in Lean).
"""
import mpmath as mp

mp.mp.dps = 40
TOL = mp.mpf("1e-25")
SIGN_TOL = mp.mpf("1e-30")
checks = 0

for p0 in (mp.mpf("0.25"), mp.mpf("0.5"), mp.mpf("0.8")):
    lam = mp.findroot(lambda t: p0 * (mp.exp(t) - 1) - t, 1.2 / (1 - p0))
    mu = p0 * mp.quad(lambda u: u * mp.exp(lam * u), [0, 1])
    for m in (2, 3, 10):
        p = p0
        lm = mp.findroot(
            lambda t: (p / m) * mp.fsum(mp.exp(t * k / m) for k in range(1, m + 1)) - 1,
            lam,
        )
        gap = lam - lm
        assert gap >= -SIGN_TOL
        assert gap <= 4 / (p * p * m) + TOL
        mu_m = mp.fsum((p / m) * (k / m) * mp.exp(lm * k / m) for k in range(1, m + 1))
        mean_bound = mp.exp(lam) * (p + 2 * lam) / m
        assert abs(mu_m - mu) <= mean_bound + TOL
        cumulative_bound = mp.exp(lam) * (lam + 2 * lam / p) / m
        for j in range(1, m + 1):
            cumulative = mp.fsum((p / m) * mp.exp(lm * k / m) for k in range(1, j + 1))
            weight = p * (mp.exp(lam * j / m) - 1) / lam
            assert abs(cumulative - weight) <= weight * cumulative_bound + TOL
            assert abs(cumulative / weight - 1) <= cumulative_bound + TOL
        checks += 3 * m + 2

assert checks == 153
print("PASS: 153 numeric inequalities; tolerance < 1e-25 (sign tolerance 1e-30)")
print("Range: p=1/4,1/2,4/5; m=2,3,10; j=1,...,m")
