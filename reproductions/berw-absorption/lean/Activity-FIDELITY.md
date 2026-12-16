# BERW R17–R18 contribution (member m4, direction d6)

## Outcome

Three standalone Lean modules formalize concrete prerequisites of Proposition 5.2 (R17, manuscript lines 558–585) and Lemma 5.3 (R18, lines 591–615). They compile with Lean 4.33.1 and the installed Mathlib. No result in this note is represented as a proof of Theorem A, the full R17 proposition, or the full R18 tail lemma.

- `Activity.lean`: the shift-window potential and exact finite-horizon activity identities, including the centered-birth sum at absorption.
- `Variance.lean`: conditional centering, martingale orthogonality, Bernoulli variance estimates, and their finite-horizon sums with birth probability `Q_s = b A_s`.
- `Tails.lean`: the two scalar estimates in R18, an explicit optimal negative-power constant, and the combined finite-product/exponential bound.
- `Audit.lean`: `#print axioms` for all 20 main declarations.
- `check.sh`: private module build, axiom audit, and forbidden-token scan, with every Lean invocation serialized by the required shared lock.
- `.scratch/final-build-audit.log`: successful output of `./check.sh` (exit 0).

## R17: exact content proved

For `Window m = Fin (m + 1) → Bool`, the parameter `m` is one less than the actual window length. The update is exactly `Fin.snoc (Fin.tail eta) birth`, i.e. removal of the oldest bit after appending a birth. If `A = count` and

`W(eta) = Σ_i (i+1) * (eta i).toNat`,

then `W` is the number of remaining copying opportunities. The proof derives, rather than assumes,

`W(step eta birth) + count eta = W eta + (m+1) * birth.toNat`.

By induction, for windows following these dynamics,

`Σ_{s<n} A_s + W_n = W_0 + (m+1) N_n`.

Declarations:

- `remainingWeight_step_add_count`
- `activity_eq_initialWeight_sub_final` (natural form and `_real` cast form)
- `activity_through_absorption` (the `W_n = 0` form)
- `centered_births_sum` and `centered_births_sum_div`
- `centered_births_sum_through_absorption` and `..._div`

The centered identity is, with `b = p/(m+1)`,

`Σ_{s<n} (J_s - b A_s) = (1-p) N_n - b (W_0-W_n)`.

At absorption the division form writes the right side as `(1-p)(N_n-μ_0)` with `μ_0 = p W_0 / ((m+1)(1-p))`, assuming `p ≠ 1`.

`Variance.lean` proves the probabilistic finite-horizon orthogonality argument explicitly from conditional expectations:

1. `covariance_eq_zero_of_condExp_eq_zero`: conditional centering of the future increment and measurability of the past increment imply zero covariance, using conditional-expectation pull-out and `L²` hypotheses.
2. `variance_sum_of_pairwise_covariance_eq_zero` and `variance_sum_martingale_differences`: exact additivity of variance for the stated finite sums.
3. `variance_sub_le_integral_of_bernoulli_condExp`: if `X²=X`, `Q` is visible, and `E[X|F]=Q`, then

   `Var(X-Q) = E[X-Q²] ≤ E Q`.

4. `variance_sum_bernoulli_sub_le`: the finite-horizon summed bound. Its specialization `variance_sum_bernoulli_sub_const_mul_le` states exactly

   `Var(Σ_{s<n}(X_s-bA_s)) ≤ b Σ_{s<n} E A_s`.

   Adaptedness, `L²`, `X_s²=X_s`, and `E[X_s|F_s]=bA_s` are explicit hypotheses. `integral_sum_bernoulli_sub_eq_zero` gives the corresponding zero-expectation identity.

## R18: exact content proved

The following are all fully proved:

- `one_sub_exp_neg_mul_ge`: for `0 ≤ u ≤ 1` and any real `c`,

  `u(1-exp(-c)) ≤ 1-exp(-(c*u))`.

- `rpow_mul_exp_neg_le`: for `θ,v > 0`,

  `v^θ exp(-v) ≤ θ^θ exp(-θ)`.

  Equality at `v=θ` shows the constant is optimal. `exp_neg_le_mul_rpow_neg` rewrites this as `exp(-v) ≤ (θ^θ exp(-θ)) v^(-θ)`, an explicit version of the manuscript's `C_θ v^(-θ)` step.

- `one_sub_mul_pow_le_exp_neg`: explicit-sign finite-power bound for a probability factor.
- `one_sub_exp_factor_pow_le_exp_neg`: combines these steps into

  `(1-ρ(1-exp(-(c*u))))^n ≤ exp(-n ρ u (1-exp(-c)))`

  under `0≤ρ≤1`, `0≤c`, and `0≤u≤1`.
- `bernoulli_exp_factor` and `one_sub_mul_le_one_sub_of_le`: the elementary one-step Bernoulli factor identities/monotonicity.

## Source fidelity and remaining gaps

| Item | Status here | What is not claimed |
|---|---|---|
| R17 path identity | Exact finite-horizon and absorbed-window versions derived from the shift dynamics | Infinite `tsum` passage and almost-sure finiteness |
| R17 variance argument | Exact finite-horizon martingale/Bernoulli theorem with explicit premises | The passage to the actual random absorption time, the infinite-time identity `Σ(J-bA)=(1-p)(N-EN)`, and hence the displayed final `Var(N)≤EN/(1-p)²` as a standalone theorem |
| R17 asymptotic activity | Not formalized | The profile theorem R23 and the limit `S∞^(m)/m^p → Z_p/(1-p²)` |
| R18 scalar estimates | Exact, including an explicit optimal `C_θ` | Conditional-expectation iteration in the BERW process, the bounds R9, renewal asymptotics, and R23 negative moments |
| R18 full tail lemma | Not formalized | Uniform `P(|L_m|>x)≤Ce^(-θx)` |
| R19–R20 | No main-result claim | Uniform integrability, MGF convergence, Gamma cumulants, mean/variance asymptotics, and the Bernoulli-first-step extended-line law |

The next mathematical gaps for full R17 are a stopped version of the proved finite-horizon variance theorem with the required integrability, passage from the absorbed finite sum to the infinite sum, and the actual conditional birth kernel `E[J_{s+1}|F_s]=bA_s` on the process model. For full R18 the remaining process-specific input is exactly the conditional iteration followed by R9 and R23; the scalar lemmas here do not replace those inputs.

No external cited theorem is used. All analytic/probabilistic prerequisites come from the installed Mathlib. There are no `sorry`, `admit`, custom `axiom`, `native_decide`, placeholder declarations, or additional hidden hypotheses. `set_option autoImplicit false` is enabled in all three source modules.

## Reproduction

From this directory:

```bash
cd /workspace/nucleus/work/projects/default/repo/.ultramath/smxpx7b5w/m4
./check.sh
```

Last run: exit 0, no compiler warnings. All 20 audited declarations report exactly `[propext, Classical.choice, Quot.sound]`. The build uses only private `.build/` output and `.scratch/` logs; the shared project sources are not modified.

For integration after review, place the three source modules under `reproductions/berw-absorption/lean/Berw/` and change the first three imports in `Audit.lean` to `Berw.Activity`, `Berw.Variance`, and `Berw.Tails`. The existing namespace is already `Berw`. Build in dependency-independent order `Activity`, `Variance`, `Tails`, then `Audit`.

## SHA-256

```text
edd70a9637c62dcde9a23db45b5cab0383ff28712b4a88d18e629c7944a68dea  Activity.lean
384c9e8dbf891be4156dd71a560ff88c6487d92ac98a3b45a178b59b72d778b2  Variance.lean
620880ebad3f240f75d55832da45518b57f8bf056c48277e0bb5f1dd37c93a86  Tails.lean
e6cd6d75801b0ed688ba9d8cecf96832cd5800c3eae1eedfd190fc98dd734a95  Audit.lean
d9d615f98f486497b7c9ff27f2b77958f53582cb8baf1c9b47824422a81812f6  check.sh
```
