#!/usr/bin/env python3
"""Recompute the explicit p=1/2 Gaussian/Mittag--Leffler example.

Expected moment equality: symbolic equality for k=0..30.
Expected quadrature agreement: absolute error < 1e-30 at 50 decimal digits.
"""
import sympy as sp
import mpmath as mp

k, q = sp.symbols("k q", positive=True)
pi = sp.pi


def ml_moment(order):
    return sp.factorial(order) / sp.gamma(1 + sp.Rational(order, 2))


def half_normal_moment(order):
    return (2**order * sp.gamma(sp.Rational(order + 1, 2))) / sp.sqrt(pi)


def main():
    for order in range(31):
        difference = sp.simplify(ml_moment(order) - half_normal_moment(order))
        assert difference == 0, (order, difference)
    print("PASS: moments k=0..30 agree symbolically (absolute tolerance 0)")

    mp.mp.dps = 50
    for value in ["0", "0.25", "1", "2"]:
        qv = mp.mpf(value)
        observed = mp.quad(lambda u: mp.exp(-qv * u - u * u / 4), [0, mp.inf]) / mp.sqrt(mp.pi)
        expected = mp.exp(qv * qv) * mp.erfc(qv)
        error = abs(observed - expected)
        assert error < mp.mpf("1e-30"), (value, error)
        print(f"q={value}: quadrature={mp.nstr(observed, 30)}")
        print(f"       erfc form={mp.nstr(expected, 30)}, |error|={mp.nstr(error, 5)}")

    # Independently evaluate all constants at p=1/2 as a consistency check.
    p = mp.mpf("0.5")
    lam = mp.findroot(lambda x: p * (mp.exp(x) - 1) - x, 1.2)
    weight = lambda s: p * (mp.exp(lam * s) - 1) / lam
    mu = p * mp.quad(lambda u: u * mp.exp(lam * u), [0, 1])
    kappa = (1 - p) / (p * mu)
    beta = mp.quad(lambda s: weight(s) * p * s ** (p - 1), [0, 1])
    assert abs(weight(1) - 1) < mp.mpf("1e-40")
    average = mp.quad(weight, [0, 1])
    assert abs(average - (1 - p) / lam) < mp.mpf("1e-30")
    print(f"p=1/2: lambda={mp.nstr(lam, 30)}")
    print(f"        mu={mp.nstr(mu, 30)}, kappa={mp.nstr(kappa, 30)}")
    print(f"        beta={mp.nstr(beta, 30)}, C_p={mp.nstr(kappa * beta, 30)}")
    print("PASS: weight normalisation and average agree; tolerances 1e-40 and 1e-30")


if __name__ == "__main__":
    main()
