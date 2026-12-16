# R8 activity second moments (member m2)

## Outcome

This is a **partial R8 result**, not a proof of Proposition 4.2 (`prop:deadlines`) and not a proof of Theorem A, B, or C. The module proves two substantive pieces:

1. the finite-horizon weighted first-moment budget in `eq:first`, including the conversion from remaining lifetimes to the manuscript's positional weight `V`;
2. the complete early-plus-late analytic estimate of `sum E U_s^2`, first for general activities and then for the literal `Berw.occupancy` of a finite labelled BERW window.

All constants are explicit. There are no `sorry`, custom axioms, `native_decide`, external-paper assumptions, R10/R23 assumptions, or stopping/limit assumptions.

The main files are

- `Berw/R8Activity.lean`: declarations and proofs;
- `Berw/R8ActivityAudit.lean`: `#print axioms` for every declaration;
- `check.sh`: serialized private build and audit;
- `logs/full-check.log`: final clean build log;
- `logs/R8ActivityAudit.log`: final axiom audit.

## Main formulas

Let

```
V = ∑ i in initial, weight p lambda (lifetime i / m).
```

### Complete weighted mean budget

`window_mean_partial_sum_le` proves, for `0 < p < 1`, `lambda > 0`, `m > 0`, every initial lifetime at most `m`, and every `N`,

```
∑ s < N, ∑ i in initial, D (p/m) m s (lifetime i)
  ≤ m * V / (p * (1-p)).
```

This is the finite-horizon form of `sum_s f_s ≤ mV/(p(1-p))` once the actual-history mean identity `f_s = sum_i D_s(i)` is supplied. The proof is self-contained from the checked recurrence library: it uses `sum_D_range_add`, nonnegativity and monotonicity of `B`, `B_n ≤ (1-p)⁻¹`, and `p*s ≤ weight p lambda s`. It does not take a limit and does not assume R7.

`sum_D_range_le_lifetime` gives the sharper one-family finite-partial-sum estimate `sum_{s<N} D_s(i) ≤ i(1-p)⁻¹`.

### Full activity-second-moment bridge

For real `c, c1, C, K, δ`, write `r` for the decay factor and assume the pointwise activity estimate

```
U s ω ≤ c/m * A s ω * r^h * (r⁻¹)^s.
```

`early_sum_integral_sq_le` proves

```
∑ s < m, ∫ U_s^2 ≤ c^2 * C * K0 * V * r^(2h)
```

from `A_s ≤ m`, `(r⁻¹)^(2m) ≤ C`, and the early mean budget `sum_{s<m} E A_s ≤ m*K0*V`.

`late_sum_integral_sq_le` proves, with all three stochastic assumptions restricted to `s in Ico m H`,

```
∑ s in Ico m H, ∫ U_s^2
  ≤ (c^2*c1^2*V^2/m^2) * H * r^(2h)
    + (c^2*K*c1*V/(δ*m)) * r^(2h) * (r⁻¹)^H.
```

Its inputs are exactly R6's shape `E A_s^2 ≤ (E A_s)^2 + K E A_s`, R7's late mean bound `E A_s ≤ c1*V*r^s`, and the tilt gap `δ/m ≤ r⁻¹-1`.

`r8_sum_integral_sq_le` joins the two over `range H`, with `2 ≤ m`, `2*m ≤ h`, and `m ≤ H`.

The strongest window-specific declaration, `r8_sum_occupancy_sq_le_of_D`, specializes `A_s` to `occupancy`. For

```
V = ∑ i in initial, weight p lambda (lifetime i / m)
```

its conclusion is

```
∑ s < H, ∫ U_s^2
  ≤ c^2*C*(p*(1-p))⁻¹*V*r^(2h)
    + (c^2*c1^2*V^2/m^2)*H*r^(2h)
    + (c^2*K*c1*V/(δ*m))*r^(2h)*(r⁻¹)^H.
```

The finite-window facts `0 ≤ occupancy ≤ m`, occupancy and squared-occupancy integrability, nonnegativity of its integral, and `V ≥ 0` are proved in the declaration. The early weighted mean budget is also proved inside it from the supplied actual-history identity `E occupancy_s = sum_i D_s(i)`.

### Direct exponential-tilt inputs

For `r = exp(-lam/m)`, the conversion lemmas prove

- `r⁻¹ = exp(lam/m)` (`inv_exp_neg_div`);
- `r ≤ 1` when `lam ≥ 0` (`exp_neg_div_le_one`);
- `(r⁻¹)^(2m) ≤ exp(2*Λ)` when `lam ≤ Λ` (`exp_tilt_early_factor`);
- `δ/m ≤ r⁻¹-1` when `δ ≤ lam` (`exp_tilt_gap`).

Thus the remaining uniform-factor input can be stated directly as `δ ≤ lambda_m ≤ Λ`; no Riemann-sum or approximation result is assumed here.

## Source-fidelity table

| Manuscript step | Declaration(s) | Status and exact scope |
|---|---|---|
| `eq:first`, total mean budget | `sum_D_range_le_lifetime`, `window_mean_partial_sum_le` | **Complete deterministic finite-horizon bound** after representing means by `D`; actual BERW trajectory mean identity is not proved here. |
| `w(i/m) ≥ p*i/m` | `weight_ge_mul`, `lifetime_le_mul_weight` | Complete for `p ≥ 0`, `lambda > 0`, nonnegative mesh point. |
| Early R8 sum, `s < m` | `integral_sq_early_of_activity_bound`, `early_sum_integral_sq_le`, `early_sum_integral_sq_le_of_D` | Complete analytic proof with explicit uniform `(r⁻¹)^(2m)` factor. The last version proves the weighted mean budget from the `D` representation. |
| Late R8 sum, `m ≤ s < H` | `integral_sq_late_of_activity_bound`, `late_sum_integral_sq_le` | Complete analytic proof; R6/R7 inputs are explicit and restricted to the source's late range. |
| Sum of geometric late errors | `geom_sum_Ico_le_of_one_lt`, `geom_sum_Ico_le_mul` | Complete, including empty ranges. Exact bounds `q^H/(q-1)` and `(m/δ)q^H`. |
| Joined R8 `sum E U_s^2` | `r8_sum_integral_sq_le`, `r8_sum_occupancy_sq_le_of_D` | **Bridge with explicit hypotheses**, including literal window occupancy in the second theorem. Not the full proposition. |
| `prop:deadlines`, `eq:cost` | none | Not fully proved: R5 comparison is not joined to this sum, actual observation-time `U` and all its R6/R7 inputs are not yet discharged, and constants are not packaged into an unspecified manuscript `C`. |
| R10, R23, Theorems A/B/C | none | Not assumed and not proved. |

## Exact remaining mathematical gaps

1. **Actual observation activity.** Define the manuscript's finite sum `U_s` over labelled entries and observation deadlines, prove its integrability, and derive the pointwise bound `hU` from the uniform estimate for `1-Phi_k(m,z)`. The present file takes `U` and `hU` explicitly.
2. **Actual-history first moment.** Discharge `hmeanD` for the `Window` trajectory by iterating the checked conditional family/occupancy recursion and applying `mean_eq_D_of_recursion`. The weighted budget after that identity is proved here.
3. **R6 second moment on the BERW history.** Prove `E A_s^2 ≤ (E A_s)^2 + K E A_s` with `K = 2*B_infty-1`, using the concrete joint-PGF comparison. This remains a hypothesis on `Ico m H`.
4. **R7 late mean and uniform activity inputs.** Derive `E A_s ≤ c1*V*r^s` and the uniform factor in `hU` from `Dupper`/renewal estimates. No mixing contraction is used in this file.
5. **Tilt-root bounds.** Supply `δ ≤ lambda_m ≤ Λ` uniformly in `m` (and suitable `δ > 0`). The conversion of those bounds into `C` and the geometric gap is proved here, but the root approximation itself is not.
6. **Final Proposition 4.2 assembly.** Apply R5's comparison bound and absorb the displayed explicit constants into a single constant depending only on `p`. This file deliberately avoids claiming that final asymptotic-constant statement.

## Reproduction and verification

Run exactly:

```bash
cd /workspace/nucleus/work/projects/default/repo/.ultramath/smxpyr32y/m2
./check.sh
```

The script uses Lean 4.33.1, the configured prebuilt Mathlib `LEAN_PATH`, private `.build` artifacts, and one compiler invocation at a time under

```text
flock /workspace/nucleus/work/projects/default/repo/.scratch/berw-abc/lean.lock -c 'nice -n 5 ...'
```

It compiles only the required integrated dependencies (`Defs`, `Window`, `Recurrence`, `Bounded`, `FamilyMoments`, `Weights`) from their unchanged shared sources, then the new module and its audit. No shared source is edited.

The final clean run compiled all 19 declarations. Every `#print axioms` report contains exactly only Lean/Mathlib's standard logical axioms:

```text
[propext, Classical.choice, Quot.sound]
```

There are linter warnings (unused unnecessary hypotheses and tactic-style suggestions), but no errors and no proof placeholders.
