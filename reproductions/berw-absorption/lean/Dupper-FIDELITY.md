# R7: `Dupper`, the `B` tail, and the PGF denominator error

Member: `m5`; direction: R7 Step 3 / `eq:Dupper` and the non-mixing part of
`eq:Dsharp`.

## Result

This submission proves, with Lean 4.33.1 and no additional mathematical
hypotheses:

1. **The full two-sided family-mean estimate `eq:Dupper`** as
   `Berw.Dupper_explicit` in `Dupper.lean`.
2. **The geometric tail estimate for the normalizer** as
   `Berw.B_infty_sub_le_explicit` in `RenewalTail.lean`.
3. **The finite-to-infinite PGF denominator substitution**, with an explicit
   positional-weight error bound, as `Berw.one_sub_Phi_limit_factor_error` in
   `PhiDenominator.lean`.

It does **not** claim full `eq:Dsharp`, R7, or Theorems A/B/C.

Throughout, $b=p/m$, $t=\lambda_m$ is a positive root of
`tiltSum (p/m) m t = 1`, $r=e^{-t/m}$, and $\lambda>0$ is a continuous root
satisfying $p(e^\lambda-1)=\lambda$. Put

$$K_p=e^{2/p},\qquad c_p=K_p^{-1},\qquad
C_p=K_p^2e^{K_p},\qquad C^{\rm tail}_p=C_p{p\over1-p}.$$

These are `DupperLowerConst`, `DupperUpperConst`, and `BtailConst`.
They are deliberately crude but strictly positive for $0<p<1$ and depend only
on $p$.

The first main theorem says that for $2\le m$, $1\le j\le m$, and $m\le n$,

$$c_p w(j/m)r^n\le D_n(j)\le C_p w(j/m)r^n.$$

This is the manuscript's complete `eq:Dupper`, not an initial-time or
scalar-renewal-only version. Its proof uses the integrated
`D_bounds_of_tilt`, direct inverse-power-sum bounds, and the newly proved root
bounds $t,\lambda\le 2/p$. In particular it does not use the discrete/continuous
root approximation, residual-chain contraction, or a mixing hypothesis.

The second main theorem says, for **every** $n\ge 0$,

$$(1-p)^{-1}-B_n\le C^{\rm tail}_p r^n.$$

The proof telescopes $D_N(m)$ over consecutive $m$-step blocks. The block
subsequence still converges to $B_\infty=(1-p)^{-1}$. The discrete-root lower
bound $t\ge\log(1/p)$ gives $r^m=e^{-t}\le p$, hence a geometric denominator
bounded below by $1-p$.

For the third result, set $E=(1-\Phi_n(j,z))-D_n(j)(1-p)(1-g(z))$.
For $0\le z\le1$ and $m\le n$, the proved estimate is

$$0\le E\le C_p C^{\rm tail}_p w(j/m)(r^n)^2.$$

This is the exact denominator-replacement input used in the manuscript's proof
of `eq:Dsharp`; it is not merely an algebraic restatement. The underlying exact
rational identity is also exposed as `one_sub_Phi_factor_error_identity`.

## Source-fidelity table

| Source | Lean declaration | Status and exact scope |
|---|---|---|
| `eq:Dupper`, Lemma 4.1 | `Dupper_explicit` | **Complete.** $0<p<1$, $m\ge2$, $1\le j\le m$, $n\ge m$, actual $b=p/m$ and $r=e^{-\lambda_m/m}$; two-sided bound with positive constants depending only on $p$. |
| Step 3: $B_\infty-B_n=O(r^n)$ | `B_infty_sub_le_explicit` | **Complete, for every $n$.** Same actual parameters and explicit $C(p)$. |
| Step 3 denominator replacement in the proof of `eq:Dsharp` | `one_sub_Phi_limit_factor_error` | **Complete component.** Both endpoints are included as $0\le z\le1$, with $1\le j\le m$ and $n\ge m$; proves both signs and an explicit $w(j/m)r^{2n}$ additive error. |
| Full `eq:Dsharp` | — | **Not claimed.** The sharp relative renewal approximation of $D_n(j)$ remains to be inserted. |

## Exact remaining gap for full `Dsharp`

One still needs, for $n\ge2m$, the sharp relative estimate

$$D_n(j)=\frac{w(j/m)r^n}{p\,\mu(p,\lambda)}
 \bigl(1+O(m^{-1}+e^{-cn/m})\bigr),$$

uniformly in $1\le j\le m$. Combining that with the third result above and
$\kappa=(1-p)/(p\mu)$ gives the source display for $1-\Phi_n(j,z)$.

The necessary scaled mixing predecessor is the manuscript's `eq:mix`:

$$\left|u_n-\frac1{m\mu_m}\right|\le \frac Cm e^{-cn/m}.$$

The companion m4 finding `tiltedRenewal_mixing_all_times` currently posted on
the board has only $2(1-p^2/4)^{\lfloor n/m\rfloor}$ on the right, without the
additional $1/m$. It therefore is **not** used here and is not sufficient by
itself for `Dsharp`. The companion m7 `eq:approx` findings are likewise not
needed by, or imported into, this standalone submission.

## Reproduction

From this directory:

```bash
bash check.sh
```

The script uses the existing integrated build at
`reproductions/berw-absorption/lean/.build`, creates only this directory's
private `.build`, serializes the entire clean build with the required
`flock .../lean.lock`, compiles the three source files in dependency order,
runs `AuditDupper.lean`, and scans the submitted sources for forbidden tokens.
No other workspace is written.

Individual logs are `Dupper.log`, `RenewalTail.log`,
`PhiDenominator.log`, and `AuditDupper.log`. The axiom audit explicitly prints
all main declarations and their supporting new lemmas; each uses only
`propext`, `Classical.choice`, and `Quot.sound`. No external literature,
external axiom, `sorry`, `admit`, `native_decide`, or project-specific axiom is
used.
