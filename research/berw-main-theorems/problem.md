# Mục tiêu: Theorems A, B, C trong BERW_absorption.tex

Nguồn nguyên văn bên dưới được trích nguyên TeX từ `reproductions/berw-absorption/source/BERW_absorption.tex`. Không đổi giả thiết, quantifier hay kết luận.

## Theorem A — R1
\begin{mainthm}\label{thm:full}
For the walk~\eqref{eq:prep}--\eqref{eq:transition}, put~$L_m=\lambda(\tau_m-m)/m-p\log m$. For every~$x\in\R$,
\begin{equation}\label{eq:conditional}
 \Pp(L_m\leq x\mid\F_\infty)\goas \exp\{-C_pZ_p e^{-x}\}\,.
\end{equation}
Let~$G$ be independent of~$Z_p$ with~$\Pp(G\leq x)=\exp(-e^{-x})$. Then
\begin{equation}\label{eq:joint}
 \left(\frac{S_m}{m^p},\frac{S_\infty^{(m)}}{m^p},L_m\right)
 \ \Longrightarrow\
 \left(Z_p,\frac{Z_p}{1-p^2},G+\log(C_p Z_p)\right)\,.
\end{equation}
The distribution function of the last coordinate is~$\mld(-C_p e^{-x})$. All polynomial moments of~$L_m$ converge. In particular, with Euler's constant~$\gamma$,
\begin{align}
 \E\tau_m&=m+\frac{m}{\lambda}\bigl(p\log m+\log C_p+p\gamma\bigr)+o(m)\,,\label{eq:mean}\\
 \Var(\tau_m)&=\frac{\pi^2(2-p^2)}{6\lambda^2}\,m^2+o(m^2)\,.\label{eq:var}
\end{align}
\end{mainthm}

The random shift can be removed with an observation made at the time of the switch. Indeed,~\eqref{eq:joint} gives
\begin{equation*}
 \left(\frac{S_m}{m^p},\frac{\lambda(\tau_m-m)}m-\log(C_p S_m)\right)
 \ \Longrightarrow\ (Z_p,G)\,.

## Theorem B — R3
\begin{mainthm}\label{thm:window}
Fix~$0<p<1$ and~$R,M>0$. There are constants~$c>0$, $C<\infty$ and~$a_0>1$, depending only on~$p,R,M$, with the following property. For~$a_0\leq a\leq m$, every deterministic window with~$V\leq Ma$, all~$|x|\leq R$ and all~$y,z\in[0,1]$, at~$n=n_m(a,x)$ we have
\begin{equation}\label{eq:pgf}
 \left|\E_\eta[y^{K_n}z^{A_n}]
 -\exp\left\{-\kappa\frac Va e^{-x}\bigl(1-y g(z)\bigr)\right\}\right|
 \leq C\left(a^{-c}+\frac{\log a}{m}\right)\,.
\end{equation}
\end{mainthm}

For fixed~$x$, if~$V/a\to v>0$, the number of families at~$n_m(a,x)$ converges to a Poisson variable with mean~$\kappa v e^{-x}$. In the limit, conditional on a count of~$k$ families, the active population is the sum of~$k$ independent geometric variables with generating function~$g$. In particular, setting~$y=0$ gives the absorption probability. Taking~$a=V$ and replacing~$x$ by~$x+\log\kappa$ shows that every sequence of windows with~$V\to\infty$ satisfies
\begin{equation}\label{eq:universal}
 \frac{\lambda T}{m}-\log(\kappa V)\ \Longrightarrow\ G\,.
\end{equation}
The number of initial ones may be much larger than~$V$.

## Theorem C — R11
\begin{mainthm}\label{thm:points}
Suppose that~$\nu_m$ converges weakly on~$[0,1]$ to a finite measure~$\nu$. Then, in distribution for the vague topology on point measures on~$E$,
\begin{equation}\label{eq:pp}
 \Xi_m=\sum_{i\in\I}\delta_{(i/m,\xi_{m,i})}
 \ \Longrightarrow\ \Xi\,,
 \qquad \Xi\sim\ppp\bigl(\kappa\,\nu(\dd s)e^{-x}\dd x\bigr)\,.
\end{equation}
Here~$\ppp$ denotes the law of a Poisson point process with the indicated intensity, assigning no mass to~$x=+\infty$. If~$v=\nu([0,1])>0$ and~$I_m$ is the label of the last family to disappear, then
\begin{equation}\label{eq:last}
 \left(\frac{I_m}{m},\frac{\lambda T}{m}-\log a\right)
