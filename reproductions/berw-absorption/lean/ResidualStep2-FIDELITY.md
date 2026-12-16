# R7 Step 2: residual renewal mixing — completed quantitative result

## Scope and outcome

This submission proves the residual-transition/renewal identification, the explicit
`m`-step minorization, geometric total-variation contraction, and the extra-block
estimate `eq:mix` in Step 2 of Lemma 4.1. It does **not** claim Theorem A, B, C,
`eq:approx`, `Dupper`, or `Dsharp`.

The final unconditional entry point is
`Berw.exists_tiltedRenewal_step2_source_form`. For every `0 < p < 1` and `m ≥ 2`,
`TiltRoot` constructs `lam > 0` and `r = exp(-lam/m)`, with `0 < r ≤ 1`, and proves
that for every `n ≥ m`,

```text
| u_n - (m * mu_m)⁻¹ |
  ≤ (2 * (4/(p*m)) * exp(4/p) * exp(p²/2)) * exp(-(p²/4) * (n/m)).
```

Here `u_n = tiltedRenewal (p/m) m r n` and
`mu_m = residualMu (tiltedInterarrival (p/m) r m) m`, exactly the integrated BERW
definitions. Equivalently, the coefficient is `C_p/m` with
`C_p = 8 * exp(4/p + p²/2) / p`, and the exponential rate is `c_p = p²/4`.
There is no hypothesis asserting renewal convergence, stationarity convergence,
`R7`, `R10`, `R23`, a stopping theorem, or a limit assertion.

## Main checked declarations

| Source argument | Checked declaration and exact content |
|---|---|
| `P^n(0,0)=u_n` | `residualPow_from_zero_of_renewal` proves the full from-zero last-renewal sum for every `n≥1`, `j<m`; `tiltedResidualPow_return_zero` specializes the diagonal to the actual BERW renewal sequence. |
| Arbitrary initial state | `residualPow_succ_prepend`, `residualPow_deterministic_prefix`, `tiltedResidualPow_m` give the exact finite `m`-step formula for every `i,j<m`. The index substitution from the manuscript is `k=m-s-1`; no limiting path argument is used. |
| Stationary law | `residualPow_stationary` promotes the integrated balance equation to every matrix power. `residualStationary_zero` identifies its zero entry with `(residualMean)⁻¹`, hence `(m*mu_m)⁻¹`. |
| Two-case minorization | `residualPow_m_minorization` proves the manuscript's `i≥d` and `i<d` cases with `d=floor(m/2)`. For `j≤d`, the pointwise lower bound is `min q ((m-d)q²)`. `tiltedResidualPow_m_minorization` instantiates `q=b` using TiltRoot positivity and the checked Step 1 lower bounds. |
| TV contraction | `residualPush_l1_le_of_minorization` subtracts the common minorant and proves exact zero-mass signed `ℓ¹` contraction by `1-(d+1)c` (ordinary TV is half this norm). `tiltedResidual_block_l1` specializes it to the actual residual kernel. |
| Uniform rate | `div_two_sq_le_residualBlockEpsilon` proves `epsilon_m≥p²/4` for `b=p/m`, `0<p≤1`; `residualBlockEpsilon_le_one` proves the complementary factor is nonnegative. |
| Iteration | `residualPow_add` proves Chapman–Kolmogorov. `tiltedResidual_error_geometric`, `tiltedResidual_error_all_times`, and `tiltedResidual_error_uniform_geometric` prove stationary-error bounds at block times and all times. In particular, all-times `ℓ¹` error is at most `2*(1-p²/4)^(n/m)`. |
| One further block | `tiltedResidualPow_m_apply_zero` rewrites the last block as `u_(m-i)`. `tiltedRenewal_mixing_one_more_block` combines its checked Step 1 exponential upper bound with the preceding mixed blocks. |
| Uniform `C/m` amplitude | `exp_half_le_of_tilt_root` uses only terms `k≥m/2+1` in the tilt equation to get `exp(lam/2)≤2/p`. Consequently `pi_m(m)≤4/(p*m)` and `residualRenewalAmplitude≤(4/(p*m))*exp(4/p)`. This avoids assuming `eq:approx` or the limit `lambda`. |
| `eq:mix` | `tiltedRenewal_mixing_of_tilt_root` proves the sharp integer-block exponential form; `tiltedRenewal_mixing_source_form_of_tilt_root` converts it to exactly `C/m*exp(-c*n/m)`. The conversion uses only `floor((n-m)/m)≥n/m-2`, moving `exp(p²/2)` into `C`. |

## Reproduction

Working directory: `/workspace/nucleus/work/projects/default/repo/.ultramath/smxpyr32y/m4`.

```bash
./check.sh 2>&1 | tee check.log
```

`check.sh` queues the serial build on the required campaign `flock`, removes only the
private `.build`, and builds these modules in order:
`ResidualMixing`, `ResidualRenewal`, `ResidualBlock`, `ResidualMinorization`,
`ResidualContraction`, `ResidualGeometric`, `ResidualUniform`, `ResidualAllTimes`,
`ResidualOneMoreBlock`, `ResidualAmplitude`, `ResidualStep2`, `ResidualStep2BigO`.
It then generates and independently compiles `ResidualStep2Complete.lean`, a single-file
bundle of the entire argument, and audits that bundle with `ResidualAudit.lean`.
The script imports the integrated, prebuilt BERW `.build` but does not modify it.
Lean is 4.33.1 with the existing Mathlib `LEAN_PATH`.

The latest `check.log` is a clean successful build. `ResidualAudit.lean` prints axiom
dependencies for 17 central/final declarations; every record is exactly
`[propext, Classical.choice, Quot.sound]`. The script's forbidden-token scan passes.
There are no placeholders, project axioms, `native_decide`, or statement-only target
assertions. Warnings are linter warnings only.

## What remains for full R7

1. Prove the analytic `eq:approx` estimates for `lambda_m`, `mu_m`, and cumulative tilted
   mass versus `w(j/m)`. The present argument deliberately does not assume them.
2. Assemble Step 3: the finite renewal-sum formula for `D_n(j)`, the `B_infty-B_n`
   tail, and the PGF denominator calculations leading to `Dupper` and `Dsharp`.
   The exact predecessor for applying the mixing bound to `D_n(j)` is the error
   `O(m⁻¹+exp(-c*n/m))` under `n≥2m`; relative normalization by `w(j/m)` also needs
   Step 1 and `eq:approx`, not the present Step 2 theorem alone.
3. No R8–R10, random-window assembly, or Theorem A/B/C statement is completed here.

No external literature result was used. All predecessors are either finite arguments in
these files or declarations in the integrated library that was specified by the task.
No shared root file or existing source was edited.
