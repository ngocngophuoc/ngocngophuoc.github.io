# Theorem C: selected-threshold Laplace and profile step

## Outcome

This is a complete compiled proof of the selection-side analytic block in
Step 1 of `thm:points` (Theorem C), together with the finite-profile weak
convergence step. It is **not** a proof of the whole of Theorem C, and it does
not assume R10 or a Poisson process.

The new work proves all of the following, with label-dependent positions:

1. `Q` is nonnegative for nonnegative weights.
2. The sharp Taylor estimate
   `|E exp(-Q) - exp(-E Q)| <= Var(Q) / 2` for every nonnegative `L²` random
   variable on a probability space.
3. For the actual finite independently selected thresholds,
   `Q_m = Σ_a c_a exp(-R_a)`, the exact mean and an independent-coordinate
   variance bound specialize this to
   `|E exp(-Q_m) - exp(-E Q_m)| <= (Σ_a c_a² exp(-2L))/2`.
4. With `c_a = κ / scale * w_a`, `0 <= w_a <= W`, and `Σ w <= M scale`, the
   error is at most `(κ² W M exp(-2L))/(2 scale)`, hence tends to zero as the
   scale tends to infinity.
5. The atomic initial profile is exactly `Σ_a (w_a/scale) δ_(p a)`, and the
   exact selected-threshold mean is `κ ∫ laplaceInner d profile`.
6. Weak convergence of finite initial profiles yields convergence of the
   scaled mean to `κ ∫ laplaceInner d ν`.
7. Convergence of the deterministic mean and of the explicit variance bound
   gives convergence of the actual expectations `E exp(-Q_m)` to
   `exp(-(limiting mean))`.

No result below uses an external-paper assertion, an assumption structure,
`native_decide`, a new axiom, or a placeholder.

## Files

- `Berw/TheoremCLaplace.lean`: all new declarations and proofs.
- `Berw/Thresholds.lean`: unchanged copy of the integrated dependency; byte
  comparison against the integrated source is recorded in
  `logs/source-provenance.log`.
- `Berw/AuditTheoremC.lean`: 14 `#print axioms` audits of the main results.
- `check.sh`: clean private build, audit, and forbidden-token scan.
- `logs/clean-build.log`: clean-build and audit output.
- `logs/audit-theorem-c.log`: the same audit output on its own.
- `logs/source-provenance.log`: dependency comparison and source hashes.

`Probe.lean` was only an early scratch proof and is not used by the module or
its reproduction script.

## Reproduction

Lean is 4.33.1, using the supplied prebuilt Mathlib on `LEAN_PATH`. From this
member directory, run exactly:

```bash
./check.sh > logs/clean-build.log 2>&1
```

The script rebuilds into the private `.build/`, invokes no parallel builds,
and serializes the whole clean build with:

```text
flock /workspace/nucleus/work/projects/default/repo/.scratch/berw-abc/lean.lock
```

It then runs `Berw/AuditTheoremC.lean` and rejects forbidden proof tokens.
The final successful run exits with status zero. Every one of the 14 audited
declarations depends only on `propext`, `Classical.choice`, and `Quot.sound`.

## Source-fidelity table

| Manuscript statement | Lean declaration | Status and hypotheses |
|---|---|---|
| Taylor formula on `[0,∞)`, line 430 and Theorem C Step 1 | `abs_exp_neg_taylor_residual_le`; `abs_integral_exp_neg_sub_exp_neg_integral_le_variance_div_two` | Complete. Exact constant `1/2`; probability measure, nonnegativity a.e., and `L²` are explicit. |
| Independent selections for each label and threshold | `integral_weighted_expNeg_firstSelectedThreshold_at`; `variance_weighted_expNeg_firstSelectedThreshold_le_at` | Complete strengthening of the old common-position lemmas: each label `a` is evaluated at its own `s a`, as required by `i/m`. |
| `Q_m = (κ/a) Σ_i w(i/m) exp(-R_i)` | `selectedThresholdQ`; `selectedThresholdQ_nonneg`; `abs_integral_exp_neg_selectedThresholdQ_sub_exp_mean_le` | Complete for finite labels and finite threshold lists. The coefficient is `c_a`; the cutoff `L` is exactly a lower bound for all thresholds. |
| Actual normalization `c_i = (κ/a) w_i` | `abs_integral_exp_neg_normalizedSelectedThresholdQ_sub_exp_mean_le` | Complete and source-parametric in `κ`, `scale`, and `w`. Requires `0 <= κ`, `0 < scale`, and nonnegative weights. Does not identify `w` with `Berw.weight`; that syntactic instantiation and its needed bounds remain separate. |
| `Var(Q_m) <= C V/a²`, which is `o(1)` in the paper | `abs_integral_exp_neg_normalizedSelectedThresholdQ_le_inv_scale`; `tendsto_normalizedSelectedThresholdQ_error_bound` | Complete under the explicit consequences `0 <= w_a <= W` and `Σ w <= M scale`. Gives the precise inverse-scale bound and its limit. No asymptotic hypothesis is hidden. |
| `E Q_m = κ ∫ (1-exp(-F))e^-x dx dν_m` | `initialProfileMeasure`; `integral_initialProfileMeasure`; `integral_normalizedSelectedThresholdQ_eq_initialProfile` | Complete for the same nonnegative, continuous `f` on every label, exactly as in Step 1. The position space needs compactness and the standard Borel/topological compatibility, satisfied by `[0,1]`. |
| Weak convergence of `ν_m` gives the limiting mean | `tendsto_integral_laplaceInner`; `tendsto_scaled_integral_laplaceInner` | Complete for Mathlib weak convergence of `FiniteMeasure`. Uses `laplaceInner` as a bounded continuous test on a compact position space. |
| Selection-side Laplace limit | `tendsto_integral_exp_neg_selectedThresholdQ` | Complete convergence theorem with two explicit deterministic inputs: the mean tends to `M`, and the displayed variance bound tends to zero. This is a bridge used by the full argument, not the full process-level Laplace identity. |

The normalization `scale` is kept symbolic rather than silently identifying it
with a natural-number window parameter. The full BERW instantiation therefore
still has to set `scale = a_m`, `p a = position(a)/m`, and `w a = weight ...`.
No quantifier or time normalization in the manuscript is changed in the
source-level bridge hypotheses.

## Exact remaining gaps toward Theorem C

1. **R10 / actual walk product approximation.** None of these declarations
   proves Proposition `eq:product`, the uniform observation PGF approximation,
   or its transfer to the walk history. Consequently the selection-side limit
   is not mislabeled as the Laplace functional of the actual `Xi_m`.
2. **Concrete weight instantiation.** The generic coefficients must be set to
   the BERW `weight p lambda (position a)` with its actual ranges and uniform
   bounds. The total-weight/profile convergence input must be connected to the
   existing `Berw.Window` initial states. This report does not assume these.
3. **Joint Laplace identity from R10.** After R10, combine the walk-side error
   with the selected-threshold limit by averaging over selections. This is not
   asserted here.
4. **Theorem C Step 2.** No approximation of compactly supported continuous
   tests, tightness argument, vague compactness, or identification of all
   subsequential limits has been proved.
5. **Theorem C Step 3.** No Poisson point process construction, uniqueness of
   the highest point, last-label joint law, or exponential/Gumbel transform is
   claimed.
6. **Theorems A and B.** Nothing in this member's work assembles them. The
   general Taylor theorem is also mathematically applicable to the variable
   `D` in Theorem B, but no actual Theorem B history or `D` is instantiated.
