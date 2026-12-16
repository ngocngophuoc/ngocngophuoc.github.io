# R23 / Mittag–Leffler prerequisites: checked contribution

## Outcome

Two modules and one axiom-audit module were checked with Lean 4.33.1 and the prebuilt Mathlib on `LEAN_PATH`:

- `MittagLeffler.lean` — exact Gamma closed form and recurrence iteration.
- `GammaRatio.lean` — the full real-order Gamma-ratio limit, uniform positive bounds, normalized mean asymptotics, and recurrence-to-moment bridges.
- `GammaRatioAudit.lean` — `#print axioms` for all 21 public lemmas.

The authoritative clean build and audit log is `clean-build-audit.log`; its command exited 0 with no compiler warnings. All 21 audited lemmas depend only on `[propext, Classical.choice, Quot.sound]`. There are no placeholders, new axioms, `native_decide`, or statement-only declarations in the two mathematical modules.

## Exact mathematical content

The existing checked kernel supplies `Berw.initialH` and R13, `initialH_succ`. This contribution imports that kernel and proves the following.

### Equation (5.2) and recurrence iteration

`initialMean p t n` is definitionally the manuscript expression

\[
\frac{\Gamma(1+t)\Gamma(n+pt)}{\Gamma(1+pt)\Gamma(n)}.
\]

For `0 < p < 1`, `t > -1`, and `n ≥ 1`, the checked results include:

- `initialMean_succ`: the exact one-step recurrence with multiplier `1 + p*t/n`.
- `initialH_eq_prod` and `initialMean_eq_prod`: finite product forms.
- `eq_initialMean_of_recurrence`: every real sequence `a` with `a 1 = initialH t 1` and the same recurrence equals `initialMean p t n`.

The last theorem is deliberately deterministic. In the paper's application `a n = E[h_t(S_n)]`; constructing that expectation and deriving its recurrence remains a separate probabilistic task.

### The manuscript's “by Stirling” step

`gammaSeq_eq_rpow_gamma_div_initialH` proves the exact identity used to obtain the ratio limit from Mathlib's proved Euler-product theorem. `tendsto_initialH_div_rpow` proves, for every real `t > -1`,

\[
\lim_{k\to\infty}\frac{h_t(k)}{k^t}=1.
\]

The proof treats positive orders using Euler's Gamma sequence, order zero separately, and negative orders using the checked shift `initialH_order_add_one`. It does not add Stirling's formula as a hypothesis.

`exists_initialH_div_rpow_bounds` converts convergence into global positive constants `c,C` such that for every `k ≥ 1`,

\[
c \le h_t(k)/k^t \le C.
\]

The finite initial segment is not dropped: `exists_pos_bounds_of_tendsto_one` uses compactness of the range together with its limit.

### Normalized exact means and reusable recurrence corollaries

For the full manuscript parameter range `0 < p < 1`, `t > -1`:

- `tendsto_initialMean_div_rpow` proves

  \[
  \frac{\operatorname{initialMean}(p,t,n)}{n^{pt}}
  \longrightarrow \frac{\Gamma(1+t)}{\Gamma(1+pt)}.
  \]

- `exists_initialMean_div_rpow_bounds` gives global positive two-sided bounds for this normalized sequence when `n ≥ 1`.
- `tendsto_div_rpow_of_recurrence` and `exists_div_rpow_bounds_of_recurrence` transfer both conclusions to any normalized real sequence satisfying the one-step recurrence.

These are the deterministic ingredients needed to pass from exact Gamma expectations to uniformly bounded real-order moments.

## Source-fidelity assessment

- **R13:** already checked in `Berw.Initial`; no claim of redoing or extending the probabilistic model is made.
- **Equation (5.2) in R23:** exact algebraic expression and iteration are proved. The probabilistic conditional expectation itself is not constructed.
- **R23 ratio asymptotic and two-sided comparison:** proved for the full real range `t > -1`, including the negative orders needed for the lower-tail argument.
- **R23 as a whole:** **not claimed**. No theorem here asserts the almost-sure Mittag–Leffler limit, positivity of `Z_p`, uniform integrability, the limiting moments `E Z_p^t`, or weak convergence of the empirical profile.
- **Theorems A, B, and C:** untouched and not claimed.

No cited E1–E3 result is used. In particular, the cited almost-sure full-memory limit is neither imported as an axiom nor hidden in a hypothesis. The external papers were not needed for these proofs and were not verified against their original publications in this contribution.

## Concrete remaining gaps

1. Define the full-history process `S_n`, its filtration, and prove the conditional expectation recurrence with integrability/measurability conditions visible.
2. Apply the tower property to instantiate the deterministic recurrence theorem with `a n = ∫ initialH t (S n)`.
3. Convert the resulting bounds into bounds for `E[(S_n/n^p)^t]`, using positivity, real-power identities, and probability-mass normalization.
4. Formalize the martingale convergence, Fatou lower-tail, uniform-integrability, and limiting-moment arguments.
5. Formalize the empirical finite measures and the weak-convergence argument at the end of R23.

## Reproduction

From this member's directory:

```bash
cd /workspace/nucleus/work/projects/default/repo/.ultramath/smxpx7b5w/m7
mkdir -p .build/Berw
cp /workspace/nucleus/work/projects/default/repo/reproductions/berw-absorption/lean/.build/Berw/Initial.olean .build/Berw/Initial.olean
export LEAN_PATH="$PWD/.build:$LEAN_PATH"
flock /workspace/nucleus/work/projects/default/repo/.scratch/berw-abc/lean.lock -c 'cd /workspace/nucleus/work/projects/default/repo/.ultramath/smxpx7b5w/m7 && nice -n 5 lean -R . -o .build/Berw/MittagLeffler.olean MittagLeffler.lean && nice -n 5 lean -R . -o .build/Berw/GammaRatio.olean GammaRatio.lean && nice -n 5 lean -R . GammaRatioAudit.lean'
```

The compiled copy of `Initial.olean` is the existing checked kernel artifact and is kept private to this member's `.build`. No shared source file or shared build file is modified.

Suggested integration, after review: place the mathematical modules as `Berw/MittagLeffler.lean` and `Berw/GammaRatio.lean`, compile them in that order, and run `GammaRatioAudit.lean` against those build artifacts.
