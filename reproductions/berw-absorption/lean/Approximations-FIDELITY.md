# R7 `eq:approx`: complete explicit bounds

## Result

`Approximations.lean` proves the full quantitative approximation block preceding
Lemma 4.1 in `BERW_absorption.tex`, for the actual continuous and discrete roots.
There are no approximation hypotheses, external assumptions, or placeholders.
The file has 37 theorem/lemma declarations and imports only `Berw.Lambda` and
`Berw.TiltRoot` (plus their integrated dependencies).

Assume $0<p<1$, $\lambda>0$, and
$p(e^\lambda-1)=\lambda$. For $m\ge2$,
`exists_discrete_root_all_eq_approx` produces a positive $\lambda_m$ satisfying
the exact discrete equation

$$\frac{p}{m}\sum_{k=1}^m e^{\lambda_m k/m}=1$$

and all of the following.

1. **Rate approximation** (`finite_tilt_gap_const`):
   $$0\le\lambda-\lambda_m\le\frac{4}{p^2m}.$$
   The sharper intermediate bound in `finite_tilt_gap` is
   $\lambda-\lambda_m\le2\lambda/(pm)$.

2. **Mean approximation** (`discreteTiltMean_eq_approx`):
   $$|\mu_m-\mu|\le\frac{e^\lambda(p+2\lambda)}{m},$$
   where `discreteTiltMean p lambda_m m` is exactly
   $\sum_{k=1}^m(k/m)(p/m)e^{\lambda_mk/m}$ and `mu p lambda` is the integrated
   source definition $p\int_0^1u e^{\lambda u}\,du$.

3. **Cumulative mass approximation** (`cumulativeTilt_relative_eq_approx`):
   for $1\le j\le m$, with $w=$ `weight` and
   `cumulativeTilt p lambda_m m j` equal exactly to
   $\sum_{k=1}^j(p/m)e^{\lambda_mk/m}$,
   $$\left|\sum_{k=1}^j\pi_m(k)-w(j/m)\right|
     \le w(j/m)\frac{e^\lambda(\lambda+2\lambda/p)}m.$$

The literal ratio form is also proved, not merely discussed:
`cumulativeTilt_relative_ratio_eq_approx` gives, for $1\le j\le m$,

$$\left|\frac{\sum_{k=1}^j\pi_m(k)}{w(j/m)}-1\right|
  \le\frac{e^\lambda(\lambda+2\lambda/p)}m.$$

Positivity of the denominator at every such $j$, including $j=1$, is proved by
`weight_pos_of_pos`. All displayed constants depend only on $p$, since $\lambda$
is the unique root determined by $p$; the Lean statement leaves that root as an
explicit parameter rather than introducing a new selector.

## Source-fidelity table

| Manuscript item | Lean object and status |
|---|---|
| $b=p/m$ and $b\sum_{k=1}^me^{\lambda_mk/m}=1$ | Existing `tiltSum (p/m) m lambda_m = 1` is the exact hypothesis of every conditional theorem. The packaged theorem obtains it from `exists_unique_tiltSum_eq_one`. |
| $r=e^{-\lambda_m/m}$, $\pi_m(k)=br^{-k}$ | `tiltedMass (p/m) (exp(-lambda_m/m)) k`; `tiltedMass_exp_neg` establishes the exact exponential form. No replacement PMF is used. |
| $\mu_m=\sum_{k=1}^m(k/m)\pi_m(k)$ | `discreteTiltMean`, printed in `audit.txt`; `discreteTiltMean_eq_right_mesh` connects it to $u e^{tu}$. Complete explicit bound. |
| $\sum_{k=1}^j\pi_m(k)$ | `cumulativeTilt`, printed in `audit.txt`; `cumulativeTilt_eq_right_mesh` connects it to $e^{tu}$. Complete explicit bound. |
| $0\le\lambda-\lambda_m\le C/m$ | Complete with $C=4/p^2$, for the actual root and every $m\ge2$ in the packaged theorem. |
| $|\mu_m-\mu|\le C/m$ | Complete with $C=e^\lambda(p+2\lambda)$. |
| $\sum_{k=1}^j\pi_m(k)=w(j/m)(1+O(1/m))$ | Complete in additive relative form and in literal ratio form, uniformly for $1\le j\le m$. Explicit real inequalities replace informal $O$ notation. |
| Source range $m\ge2$ | Preserved in all three packaged existence theorems; comparison lemmas separately hold for every $m>0$. |

## Proof content

* Right and left mesh rules are compared cell by cell with the interval
  integral. Their difference telescopes, yielding variation$/m$ error.
* At the continuous root this gives $1\le F_m(\lambda)\le1+\lambda/m$.
  Exponential convexity gives the finite-sum lower derivative inequality;
  combining these proves the root separation estimate.
* For the mean, $u\mapsto u e^{tu}$ is monotone on $[0,\infty)$. The proof
  separates its mesh error from the tilt-parameter error and uses
  $u(e^{tu}-e^{su})\le(t-s)e^t$ for $0\le u\le1$.
* For cumulative mass, each cell uses
  $|e^a-e^b|\le e^\lambda|a-b|$ on $(-\infty,\lambda]$ and
  $|\lambda_m(k/m)-\lambda u|\le\lambda/m+(\lambda-\lambda_m)$.
  Summing cell errors and using $w(s)\ge ps$ gives the relative estimate.

No web literature or previous-paper result was used.

## Reproduction and audit

From this directory:

```bash
cd /workspace/nucleus/work/projects/default/repo/.ultramath/smxpyr32y/m7
bash check.sh
```

`check.sh` deletes only the private `.build` directory, uses the existing
prebuilt integrated `Berw` library, and serializes each Lean 4.33.1 invocation
with the required `flock .../berw-abc/lean.lock -c 'nice -n 5 ...'` mechanism.
It changes no shared source or build file. `reproduction.log` is the captured
successful final run; `build.log` is the compiler output and `audit.txt` is the
submission audit. The final run exited 0 and the forbidden-token scan passed.

`Audit.lean` prints the two exact source-mass definitions and audits all eight
main approximation declarations. Every audited theorem reports exactly
`[propext, Classical.choice, Quot.sound]`; there is no project axiom or hidden
assumption bridge.

## Remaining gaps

This submission proves the approximation input `eq:approx`, **not all of R7**.
It does not prove residual-chain matrix-power identification, the explicit
minorization/contraction `eq:mix`, `Dupper`, `Dsharp`, R8--R10, or Theorems
A/B/C. The rate/mean/cumulative results are ready for use in those later steps;
no unproved contraction or product approximation is assumed here.
