#!/usr/bin/env python3
"""Exact small-case checks for equations (3.2)--(3.4).

Expected: equality in exact rational arithmetic (tolerance 0) for every case.
This is independent executable evidence, not a substitute for the Lean proof.
"""
from fractions import Fraction


def b_sequence(b, m, N):
    # B is a function on integers; negative indices are exactly zero.
    B = {n: Fraction(0) for n in range(-m - 1, 0)}
    for n in range(N + 1):
        B[n] = Fraction(1) + b * sum((B[n - k - 1] for k in range(m)), Fraction(0))
    return B


def formula(B, b, m, n, j, z):
    D = B[n] - B[n - j]
    return 1 - (1 - z) * D / (1 + (1 - z) * (B[n] - 1))


def recursive_table(b, m, N, zs):
    F = {0: {(j, z): (Fraction(1) if j == 0 else z)
             for j in range(m + 1) for z in zs}}
    for n in range(N):
        F[n + 1] = {}
        for j in range(m + 1):
            for z in zs:
                if j == 0:
                    F[n + 1][j, z] = Fraction(1)
                else:
                    F[n + 1][j, z] = F[n][j - 1, z] / (
                        1 + b * (1 - F[n][m, z]))
    return F


def main():
    checks = 0
    zs = [Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1)]
    for m in range(1, 5):
        for p in [Fraction(1, 3), Fraction(1, 2), Fraction(4, 5)]:
            b = p / m
            N = 8
            B = b_sequence(b, m, N)
            F = recursive_table(b, m, N, zs)
            for n in range(N + 1):
                assert B[n] >= 1
                if n < N:
                    assert B[n + 1] - B[n] == b * (B[n] - B[n - m])
                    checks += 1
                for j in range(m + 1):
                    for z in zs:
                        observed = F[n][j, z]
                        expected = formula(B, b, m, n, j, z)
                        assert observed == expected, (m, p, n, j, z, observed, expected)
                        checks += 1
    # Exact finite-product upper bound, including the empty product.
    for us in [[], [Fraction(0)], [Fraction(1, 5), Fraction(2, 7), Fraction(3, 2)]]:
        U = sum(us, Fraction(0))
        product = Fraction(1)
        for u in us:
            product /= 1 + u
        assert product <= 1 - U + U * U
        if U <= 1:
            assert 1 - U <= product
        checks += 2
    print(f"PASS: {checks} exact rational recurrence/product checks; tolerance = 0")
    print("Ranges: m=1..4, p=1/3,1/2,4/5, n=0..8, j=0..m, z=0,1/3,1/2,1")


if __name__ == "__main__":
    main()
