# BERW Theorem C: checked random-threshold prerequisites

## Files

- `TheoremC.lean`: self-contained Lean module (`import Mathlib` only), in namespace `Berw`.
- `TheoremCAudit.lean`: `#print axioms` for every public claimed theorem below.
- `final-build.log`: successful private build and axiom audit with Lean 4.33.1 / the installed Mathlib.

No shared project file was edited. No `sorry`, `admit`, `axiom`, `native_decide`, or added external assumption is used.

## Checked mathematics

### Independent threshold selections (`thm:points`, Step 1, lines 459--470)

- `selectionProbability` is exactly `1 - exp(-f)`, packaged in `[0,1]` under `0 <= f`.
- `selectionMeasure` is the finite product of heterogeneous Bernoulli laws.
- `tailF f tau x = sum_i, if tau i < x then f i else 0`, exactly the nested test functions `sum_l f_l(s) 1_{x_l < x}`.
- `firstSelectedThreshold` is the minimum selected threshold, with `top = +infinity` for the empty selection.
- `selectionMeasure_noSelectionBefore_real` computes the rectangular survival probability as a product.
- `selectionSurvival_real` and `firstSelectedThreshold_survival_real` prove the manuscript's `eq:select` exactly:
  `P(x <= R) = exp(-tailF f tau x)`. Thresholds need not be distinct or ordered, and ties are handled.
- `noSelectionBefore_eq_firstSelectedThreshold` identifies the rectangle event with the survival event.

### Conditional joint labels and the mean integral (lines 470--484)

- `labelSelectionMeasure` is the independent product over family labels.
- `jointSelectionSurvival_real` proves the finite-label conditional joint identity
  `P(forall a, x a <= R a) = exp(-sum_a tailF (f a) tau (x a))`.
- `integral_expNegWithTop_eq_integral_cdf` proves a general finite-probability CDF identity, including an atom at `+infinity`.
- `laplaceInner` is exactly
  `integral x, (1 - exp(-tailF (fun i => f i s) tau x)) * exp(-x)`.
- `integral_expNeg_firstSelectedThreshold` proves `E exp(-R) = laplaceInner f tau s` for each position mark `s`.
- `integral_weighted_expNeg_firstSelectedThreshold` proves
  `E (sum_a c a * exp(-R a)) = sum_a c a * laplaceInner (f a) tau s`
  for arbitrary real weights, using exact coordinate marginalization of the product law.

### Bounded continuity and variance prerequisites

- `continuous_laplaceInner`, `laplaceInner_nonneg`, and `laplaceInner_le_exp` prove the bounded-continuous input to the weak-convergence statement at lines 483--484. Explicitly, if `L <= tau i` for every `i`, then
  `0 <= laplaceInner f tau s <= exp(-L)`.
  The proof uses the integrable dominating function `indicator (Ioi L) (fun x => exp(-x))`, not the nonintegrable function `exp(-x)` on all of `R`.
- `variance_expNeg_firstSelectedThreshold_le` proves
  `Var(c exp(-R)) <= c^2 exp(-2L)`.
- `variance_weighted_expNeg_firstSelectedThreshold_le` uses `variance_sum_pi` and proves
  `Var(sum_a c a * exp(-R a)) <= (sum_a c a^2) * exp(-2L)`.
  All necessary `L^2` facts are proved from finiteness; no hidden moment premise is added.

## Source-fidelity limits and remaining gaps

This is **not Theorem C**, and it does not assume Proposition 4.3 (R10), a PPP, vague convergence, or a last-label law. It is a checked formalization of the exact finite-selection calculations and analytical prerequisites in Step 1.

The following steps remain:

1. Apply R10 uniformly in the selections to obtain `E exp(-Q_m) + o(1)` for the BERW disappearance process itself. R10 is not proved here.
2. Specialize `c_a` to `(kappa/a) * w(i_a/m)`, derive the paper's particular `Var(Q_m) <= C V/a^2` from bounds on `w`, and prove the Taylor estimate `|E exp(-Q_m) - exp(-E Q_m)| <= Var(Q_m)/2`. The general variance bound above does not by itself prove these two assertions.
3. Apply weak convergence `nu_m -> nu` to the now-proved bounded continuous inner integral. The convergence of measures and this final application are not included here.
4. Formalize approximation by continuous compactly supported tests, vague tightness, identification of the Poisson limit, and the highest-point/last-label argument (Steps 2--3). None of these is represented as an axiom or a statement-only definition.

## Reproduction commands

From this member directory (the commands used for the supplied log):

```bash
mkdir -p .build
flock /workspace/nucleus/work/projects/default/repo/.scratch/berw-abc/lean.lock -c '
  cd /workspace/nucleus/work/projects/default/repo/.ultramath/smxpx7b5w/m1 &&
  nice -n 5 env LEAN_PATH=".build${LEAN_PATH:+:$LEAN_PATH}" \
    lean -R . -o .build/TheoremC.olean TheoremC.lean &&
  nice -n 5 env LEAN_PATH=".build${LEAN_PATH:+:$LEAN_PATH}" \
    lean -R . TheoremCAudit.lean'
```

For integration without changing module names, place both `.lean` files in `reproductions/berw-absorption/lean/` and run the same two `lean` commands there. The main file has no dependency on existing `Berw.*` modules; it can also be reviewed and compiled independently.

## Axioms

All fourteen audited public theorems have exactly the standard dependencies:

```text
[propext, Classical.choice, Quot.sound]
```

See `final-build.log` for the declaration-by-declaration output.
