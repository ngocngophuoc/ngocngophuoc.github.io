# BERW R22/R7 renewal kernel (member m2)

This is a self-contained Lean extension of the existing `Berw.Defs` and
`Berw.Recurrence` modules. No shared project file was changed. The entry point
is `Berw/RenewalKernel.lean`; `check.sh` performs a clean private build using
the swarm Lean lock and runs `Berw/Audit.lean`.

## Exact checked contributions

### R22: bounded monotone recurrence (complete)

`Berw/Renewal.lean` proves, for `0 ≤ b` and `m*b < 1` (so `p = m*b`):

- `B_monotone`, `B_le_succ`: `B_n` is nondecreasing;
- `B_le_inv_one_sub`: `B_n ≤ (1-m*b)⁻¹`;
- `D_nonneg`: `0 ≤ D_n(j)`;
- `B_has_limit`, `tendsto_B`, `B_limit_eq`: the limit is exactly `(1-m*b)⁻¹`.

The limit proof passes to the limit in the original finite-history recurrence;
it does not assume a renewal theorem.

### The tilt at the start of R7 (complete definition/existence result)

`Berw/TiltRoot.lean` defines
`tiltSum b m t = b * Σ_{k=1}^m exp(t*k/m)` and proves:

- `exists_unique_tiltSum_eq_one`: for `b>0`, `m≥1`, `m*b<1`, there is a unique
  `t>0` with `tiltSum b m t = 1`. Continuity, strict monotonicity and the
  intermediate-value argument are proved. The explicit point `log b⁻¹` supplies
  the high endpoint.
- `exists_tiltedRenewal_r`: the corresponding `r>0`, `r≤1`, and unit-sum
  normalization exist;
- `tiltedRenewal_norm_of_root`, `tiltedMass_exp_neg`: exact conversion between
  the exponential root and `tiltedMass b r k = b*r⁻ᵏ`.

### R7, Step 1: renewal recursion and quantitative bounds

`Berw/RenewalMass.lean` uses integer-indexed increments, with all pre-initial
increments zero. It proves `u_n = r⁻ⁿ(B_n-B_{n-1})` satisfies exactly the
renewal recurrence, including the `min(n,m)` form:

- `renewalIncrement_rec`, `tiltedRenewal_rec`, `tiltedRenewal_rec_min`;
- `renewalIncrement_zero`, `tiltedRenewal_zero` and the negative-index rules;
- nonnegativity of the increments and tilted masses.

`Berw/RenewalBounds.lean` proves the manuscript's estimates with explicit
constants. Let `C` bound all `π_m(k)` and assume their sum is one:

- `tiltedRenewal_lower_bound`: `b ≤ u_n` for `n≥1` (take `b=p/m`);
- `tiltedRenewal_initial_upper_bound`: for `1≤n≤m`,
  `u_n ≤ C(1+C)^(n-1)`;
- `tiltedRenewal_upper_bound`: the resulting uniform bound
  `u_n ≤ C(1+C)^(m-1)` for every `n≥1`;
- `tiltedRenewal_exp_upper_bound`: `u_n ≤ C*exp(C*m)`;
- `b_le_tiltedMass`, `tiltedMass_le_last`: for `0<r≤1`, `b≤π_m(k)` and
  `π_m(k)≤π_m(m)` for `1≤k≤m`;
- `tiltedRenewal_bounds_of_tilt`: packaged two-sided bounds with `C=π_m(m)`.

These are proofs, not formal statements with the bounds as hypotheses. The
normalization can now be obtained from `exists_tiltedRenewal_r` under the
manuscript's parameter assumptions.

### R7, Step 2: finite residual-life kernel and stationary law (partial)

`Berw/ResidualLife.lean` formalizes states `0,…,m-1` by `Finset.range m`.
From zero the chain selects `J-1`; otherwise it decrements. It proves:

- row sums are one (`residualTransition_row_sum`);
- the tail-sum formula (`residualTail_sum`);
- `rho_j = P(J>j)/(m*mu_m)` is normalized (`residualStationary_sum`);
- the full stationary balance equation (`residualStationary_balance`).

`Berw/ResidualTilt.lean` specializes all of these to the actual truncated
`π_m` law, proves nondegeneracy of its mean for `m≥2`, and packages the finite
chain result in `tiltedResidual_chain` and `tiltedResidualStationary_nonneg`.

### R7, Step 3: exact return to family means (algebraic part)

`Berw/RenewalFamily.lean` proves:

- `D_eq_sum_renewalIncrement`, `D_eq_tilted_sum`, `D_eq_nat_tilted_sum`:
  the exact last-`j`-increment and tilted-sum formulas;
- `cumulative_tiltedMass`:
  `(1/m) Σ r⁻ˡ = (r/p) Σ π_m(k)` when `p=m*b`;
- `D_lower_of_tilted_lower`, `D_upper_of_tilted_upper`, `D_bounds_of_tilt`:
  direct two-sided bounds on `D_n(j)` obtained termwise from Step 1.

`Berw/RenewalPhi.lean` proves the final substitution
`(1-z)/(1+(1-z)(B∞-1)) = (1-p)(1-g(z))`
(`B_infty_geometric_identity`) and convergence of the explicit PGF denominator
(`tendsto_Phi_denominator`).

## What is not claimed

This is **not a proof of all of Lemma 4.1**, and it does not prove R8–R10 or
Theorems A, B, C. The exact remaining steps are:

1. Step 2's identification of matrix powers with the renewal sequence, its
   explicit `m`-step minorization, and the total-variation contraction bound
   `|u_n-(m*mu_m)⁻¹| ≤ C*m⁻¹*exp(-c*n/m)` are not formalized. The finite
   transition/stationarity calculations above do not provide this estimate.
2. The comparisons in `eq:approx` between `lambda_m`, `lambda`, `mu_m`, `mu`,
   and the relative approximation of cumulative tilted mass by `w(j/m)` are
   not formalized.
3. Consequently the final weight forms `eq:Dupper` and `eq:Dsharp`, and the
   later dependence-error/product arguments R8–R10, remain open here.

The residual-life development is a finite real-matrix/counting formalization,
not a measure-theoretic construction of a Markov probability space. No
probabilistic main result is inferred from it.

## Build and axiom audit

From this directory, run:

```bash
./check.sh
```

The script builds the two existing dependencies from the unmodified main
sources and all new modules in dependency order under the shared lock. Its
output is in `.scratch/check.log`. The latest clean run exited 0. All audited
declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
There are no `sorry`, `admit`, project `axiom`, `native_decide`, or placeholder
proofs. Compiler output has only linter warnings about unnecessary tactic
sequencing in `Renewal.lean` and `RenewalMass.lean`.

Import graph:

```text
existing Defs -> Recurrence -> Renewal -> RenewalMass -> RenewalBounds
                                      \-> ResidualLife -> ResidualTilt
ResidualLife -> TiltRoot
RenewalBounds -> RenewalFamily
Renewal -> RenewalPhi
{RenewalFamily, ResidualTilt, TiltRoot, RenewalPhi} -> RenewalKernel -> Audit
```
