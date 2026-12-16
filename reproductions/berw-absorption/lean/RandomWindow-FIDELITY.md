# Direction 6: BERW label thinning and random-window mixing

## Result

Two self-contained Lean modules close substantive steps in the proofs of
Theorem B and Corollary 2.1 of `BERW_absorption.tex`.

* `RandomWindow.lean` constructs independent label selections as a finite
  product of Bernoulli measures and proves the exact conditional PGF identity
  used at manuscript lines 420--425.  It specializes that identity to the
  actual `Berw.Window` family counts, proves the exact mean and variance of the
  manuscript's two-valued random exponent `D`, gives the exact independent
  Laplace product, and proves the displayed variance inequalities.
* `RandomWindowMixing.lean` proves the cutoff/tightness argument at manuscript
  lines 173--182.  The principal quantitative estimate is
  `|E[f(R)C]-E[f(R)Q(R)]| ≤ F*err + 2F*P(R>M)`.  It then proves the full
  gamma--M--m convergence argument from weak convergence of the random ratio
  and a uniform deterministic CDF approximation on each cutoff region.

No theorem about R10, R23, stopping, or a limiting PPP is assumed.  No main
Theorem A/B/C is claimed merely from these bridge theorems.

## Main declarations and source fidelity

| Declaration | Exact proved content | Source status |
|---|---|---|
| `integral_labelThinning_pgf` | For every finite label type, `y : unitInterval`, real `z`, and `A : ι → ℕ`, independent selection gives `E ∏(if selected then z else 0)^A_i = y^(card nonemptyLabels A) z^(∑A_i)`, including `0^0=1`. | **Complete** conditional identity at lines 420--425. |
| `integral_labelThinning_window_pgf` | The same formula for actual `familyCount η`, with total exponent `occupancy η` by the integrated `sum_familyCount`. | **Complete** actual finite BERW-window specialization; not yet averaged over a trajectory law. |
| `integral_twoChoiceWeight`, `variance_twoChoiceWeight` | Exact mean and variance for independent weights taking distinct values on selected/unselected labels. | Auxiliary exact independence calculation. |
| `integral_theoremBExponent` | For the actual `theoremBExponent`, `E D = κ exp(-x) * ((∑w)/a) * (1-y*g(z))`.  Unselected labels contribute `1-g(0)=1`, as required by the source. | **Complete** mean at line 429. |
| `variance_theoremBExponent` | `Var(D) = y(1-y) * ((κ exp(-x)/a)*g(z))^2 * ∑w^2`. | **Complete**, stronger than the bound at line 429. |
| `variance_theoremBExponent_le_sq_weight_sum` | Drops `y(1-y) ≤ 1`. | **Complete** `O(a^(-2)∑w^2)` step. |
| `sum_sq_le_sum_of_weights_mem_Icc`, `variance_theoremBExponent_le_weight_sum` | If every `w_i ∈ [0,1]`, then `∑w_i^2 ≤ ∑w_i`, and the corresponding `O(V/a^2)` variance bound holds. | **Complete** weight comparison. |
| `integral_exp_neg_theoremBExponent` | Exact product formula for `E exp(-D)` under independent selection. | **Complete** additional exact law; not replaced by a Taylor approximation here. |
| `integral_test_cdf_sub_le_truncated` | For nonnegative `κ`, CDF-valued `C,Q`, bounded continuous `f` with `|f|≤F`, measurability hypotheses, and cutoff error `err`, the error of their expectations is at most `F*err+2F*μ.real {M<R}`. | **Complete** quantitative form of the cutoff argument in Corollary 2.1. |
| `isTightMeasureSet_range_map_of_tendstoInDistribution` | A weakly convergent sequence of real random variables has tight laws, using compactness of the sequence plus its limit and Prokhorov. | **Complete** tightness predecessor; not an extra tightness hypothesis. |
| `exists_forall_real_tail_le_of_tendstoInDistribution` | Converts tightness to a uniform real tail bound for nonnegative ratios. | **Complete** tail form used by the manuscript. |
| `tendsto_mixed_cdf_tests` | From `R_m ⇒ W`, `err_m→0`, CDF bounds and the uniform approximation on every `{R_m≤M}`, proves convergence of `E[f(R_m)C_m]` to the exact mixed-Gumbel expectation. | **Complete random-window mixing bridge**, with the deterministic CDF approximation explicitly retained as `hcdf`. |
| `tendsto_randomWindow_gumbel_cdf_tests` | Source-shaped version for nonnegative `R_m,W` and limiting integrand `f(W) exp(-κ W exp(-x))`. | **Complete CDF-test mixing theorem** under the stated deterministic input. |
| `integral_mul_condExp_of_aestronglyMeasurable` | Pull-out identity `E[g * E[X|m]] = E[gX]` for `m`-measurable `g`. | **Complete** conditional-expectation interface; no independence hidden. |

The bounded continuous extension `mixedGumbelCDF` uses `max r 0`.  It is
identical to `exp(-κ r exp(-x))` for `r≥0`, which includes all source ratios
`V/a`; the final source-shaped theorem removes the extension on both `R_m` and
`W`.

## Reproduction and audit

Environment: Lean 4.33.1, existing prebuilt Mathlib and the integrated BERW
`.build` directory on `LEAN_PATH`.  From this directory run:

```bash
./check.sh
```

The script removes only this member's private `.build`, serializes each actual
Lean invocation with the required `flock .../lean.lock -c 'nice -n 5 ...'`,
rebuilds both modules, runs `RandomWindowAudit.lean`, and scans for forbidden
proof placeholders.  Relevant files:

* `check.log`: complete clean reproduction log;
* `audit.log`: 22 `#print axioms` records;
* `RandomWindowAudit.lean`: declarations audited.

The clean run passed.  Every audited declaration depends exactly on
`propext`, `Classical.choice`, and `Quot.sound`; there are no unexpected
axioms, `sorry`, `admit`, placeholders, `native_decide`, or project axioms.
No shared source or build file was edited.

Source hashes for the checked inputs:

```text
8f82279deacde5a1f28e80b9989b15d6bc0b364ca7af19d0cfb861eeb3f20b37  RandomWindow.lean
280531993bf07a60e211d299521f82306bbf0b7e1e1171c6349dcdab68a10739  RandomWindowMixing.lean
1169ee5efc991ce2a765f99f39e8576877038d6f5870be5572dd493325502d5c  RandomWindowAudit.lean
4cdaaaf4a1e19d71d59039c7ddde4f8268caafcb43eada8a39b1218ffccbf5f2  check.sh
```

## Exact remaining gaps

1. **R10 and the actual trajectory law remain unproved.**  The mixing theorem's
   `C_m` is an abstract conditional CDF.  These files do not construct the full
   observation-time BERW trajectory PGF or the uniform joint product
   approximation R10.
2. **Full Theorem B is not claimed.**  To finish its proof one must instantiate
   R10 for the randomly selected arguments, average that uniform product error
   over selections, and combine it with the exponential Taylor error and the
   exact thinning/mean/variance identities above.  The Taylor theorem itself is
   not reproved or silently imported here.
3. **Full Corollary 2.1 is not claimed.**  One must define
   `C_m = P(λT/m-log(a_m)≤x | initial window)` for the actual BERW process,
   derive `hcdf` from the `y=0` case of Theorem B with
   `err_m=C(a_m^(-c)+log(a_m)/m)`, prove that error tends to zero from
   `a_m→∞` and `a_m≤m`, and package the resulting CDF tests as convergence in
   distribution of `(V/a_m, λT/m-log(a_m))` to `(W,G+log(κW))`.  The present
   result proves the substantive bounded-test/CDF mixing limit, not that final
   law-topology wrapper.
4. The general exponent formulas permit arbitrary real `w` where division by
   `a` is algebraic.  The source's positivity/range conditions must be supplied
   at instantiation; the variance-to-`V` theorem explicitly requires the actual
   `w_i∈[0,1]` conditions.

These are genuine remaining dependencies, not fields in an `Extra Assumption`
structure and not assertions used as if R10 or a main theorem were proved.
