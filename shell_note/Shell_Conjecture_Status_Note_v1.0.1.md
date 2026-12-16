---
title: "The Shell conjecture: status report, December 2026"
subtitle: "A summary note building on *Compressing the Riemann Hypothesis into a Single Quadratic Form* (Zenodo, 9 March 2026)"
author: "Craig Colenso"
date: "16 December 2026. Version 1.0.1. doi:10.5281/zenodo.25300285"
---

> **Status.** This is a summary note, not a research paper. It has not been peer reviewed. The Shell conjecture is open, and no proof of it is proposed here. The note records what was established about the conjecture between 13 and 16 December 2026, and it corrects three statements of the March paper [C26]. Two companion preprints [C26b, C26c] came out of the same work (§4.5). Proofs that are not written out here are in the working notes listed in Appendix A.

**Labels.** **[Proved]**: a complete proof is in this note or in the working notes, and a second reader has gone through it line by line. The readers were AI systems directed by the author (§8), so this is weaker than refereeing. **[Proved, one reader]**: a complete proof is written out, and so far only the system that wrote it has read it. **[Proved, given Input]**: resting on a named outside result. **[Input]**: an outside result, used as stated. **[Computed]**: a number printed by one of the scripts that accompany this note. **[Calculation]**: derived by one system and not yet checked by a second. **[Heuristic]**: not proved. **[Classical]**: standard, cited from memory.

## Summary

1. **The conjecture (March 2026).** A sum of squares $Q$, built from running sums of the Möbius function over a block of integers, stays below a fixed power of the logarithm. The March paper showed that the Riemann Hypothesis is equivalent to the much weaker bound $Q\ll A^{\varepsilon}$.
2. **Its exact strength (new relative to [C26]).** Shell with exponent $C$ is the same statement as $M(x)\ll\sqrt x\,(\log x)^{C/2-1}$ for the Mertens function $M$. It implies RH, and it implies that no zero of $\zeta$ has multiplicity above $C/2$.
3. **Its true size (new relative to [C26], and a correction).** On a dyadic block, on logarithmic average and under (AP), $Q$ grows like $(\log A)^2$, with mean constant $D\approx0.118$. On the wider window used for the tables of the March paper, under (H) and for almost all $A$, it grows like $(\log A)^3$. The March paper reported growth like $\log A$. All twelve earlier values of $Q$ were recomputed and reproduced, up to $A=6.3\times10^8$. Averaged over each decade, the data follow the new prediction to within 2%, with no fitted constant.
4. **What it follows from (new relative to [C26]).** RH together with the Gonek–Hejhal conjecture gives Shell with $C=5$. RH together with Sun's theorem on negative moments [Sun26] and a statement that triples of very close zeros are rare gives $C=9/2$. The expected truth is every $C>2$ and not $C=2$.
5. **What blocks a proof.** Groups of three or more zeros packed inside one mean spacing. Under RH and Sun's theorem on negative moments [Sun26], lone zeros and close pairs are already paid for at the level $C=9/2$. No known tool sees below the mean spacing.
6. **A by-product.** The December work led to a new bound for $M(x)$ under RH alone, $|M(x)|\le\sqrt x\exp\big((C_*+o(1))\sqrt{\log x}/(\log\log x)^{3/2}\big)$ with $C_*=3.7294\ldots$, written up in two companion papers. It gives $Q_d(N)\le\exp\big((2C_*+o(1))\sqrt{\log N}/(\log\log N)^{3/2}\big)$, which is far from Shell (§4.5).

## 1. The conjecture

Throughout, $\mu$ is the Möbius function, $M(x)=\sum_{n\le x}\mu(n)$, and
$$B(x)=\sum_{n\le x}\mu(n)\sqrt n\,\log n .$$
For integers $0\le a<b$ and real $t$ put $S_a(t)=B(\min(t,b))-B(a)$, and
$$Q(a,b)=\frac{S_a(b)^2}{b^2}+\sum_{n=a+1}^{b-1}S_a(n)^2\,\frac{2n+1}{n^2(n+1)^2}.\tag{1.1}$$
This is the quadratic form $Q(A)$ of [C26, Theorem 1.2], with $(A_0,A_1]=(a,b]$. It is a sum of squares with positive weights. It has two other exact forms **[Proved]**:
$$Q(a,b)=2\int_a^\infty S_a(t)^2\,\frac{dt}{t^3}=\frac1\pi\int_{-\infty}^{\infty}\Big|\sum_{a<k\le b}\frac{\mu(k)\log k}{k^{1/2+it}}\Big|^2\frac{dt}{1+t^2}.\tag{1.2}$$
The first holds because $S_a$ is constant between integers and $\int_n^{n+1}2t^{-3}\,dt=(2n+1)/(n^2(n+1)^2)$. The second is the identity of [C26, Theorem 4.8]. It holds for every window.

**Shell conjecture** [C26, Conjecture 4.10]. There is a constant $C$ such that $Q(a,b)\ll(\log b)^C$ on dyadic blocks $a\sim b/2$.

To have one definite statement, fix the block: $Q_d(N)=Q(\lfloor N/2\rfloor,N)$ for $N\ge2$, and write

> **Shell($C$):** $\;Q_d(N)\le K(\log 2N)^C$ for all $N\ge2$, for some constant $K$.

**Two windows.** The conjecture is stated in [C26] for the dyadic block. The numerical tables of [C26] were computed on the wider window $(X^{0.45},X^{0.55}]$, that is, up to rounding of the endpoints, on $(N^{r},N]$ with $r=9/11$. Write $Q_r(N)=Q(\lfloor N^r\rfloor,N)$ for that window. The two windows behave differently (§3), so they are kept apart below.

## 2. Exact strength

**Theorem 2.1** **[Proved]**. For every real $C\ge0$ the following are equivalent.

(i) $Q_d(N)\ll(\log 2N)^C$ for all $N\ge2$.

(ii) $M(x)\ll\sqrt x\,(\log 2x)^{C/2-1}$ for all $x\ge1$.

*Proof.* Let $x\ge1$ be real and $N=\lfloor2x\rfloor$. Then $\lfloor N/2\rfloor=\lfloor x\rfloor$, the integers in $(\lfloor x\rfloor,N]$ are those in $(x,2x]$, and the first form in (1.2) reads
$$Q_d(N)=2\int_x^{2x}\big(B(t)-B(x)\big)^2\frac{dt}{t^3}+\frac{(B(2x)-B(x))^2}{(2x)^2}.\tag{2.1}$$
*(ii) implies (i).* Partial summation gives $B(x)=\sqrt x\log x\,M(x)-\int_1^xM(t)\,\frac{\log t+2}{2\sqrt t}\,dt$, so $B(t)\ll t(\log 2t)^{C/2}$. Put this in (2.1).

*(i) implies (ii).* The last term of (2.1) alone gives $|B(2x)-B(x)|\le2K^{1/2}x(\log 4x)^{C/2}$ for $x\ge1$. Summing over $x/2,x/4,\dots$ gives $|B(x)|\le2K^{1/2}x(\log 2x)^{C/2}$. Partial summation in the other direction,
$$M(x)=1+\frac{B(x)}{\sqrt x\log x}+\int_2^xB(t)\Big(\frac1{2t^{3/2}\log t}+\frac1{t^{3/2}\log^2t}\Big)dt\qquad(x\ge2),$$
gives (ii). $\blacksquare$

The step (ii) implies (i), in the finite form $Q_d(N)\le16(\log N)^2W^2$ whenever $|M(n)|\le\sqrt N\,W$ for $\lfloor N/2\rfloor\le n\le N$, is checked in Lean 4 as `shellQ_of_mertens` (file in Appendix A).

The same argument with $N^{\varepsilon}$ in place of $(\log 2N)^C$ shows that RH holds if and only if $Q_d(N)\ll_\varepsilon N^{\varepsilon}$. This is the equivalence of [C26, Theorem 5.1] for the block used here, by a short route.

**Corollary 2.2.** Suppose Shell($C$) holds.

(a) **[Proved]** RH holds.

(b) **[Classical]** $C\ge2$, because $M(x)=\Omega_\pm(\sqrt x)$. Shell(2) is the statement $M(x)=O(\sqrt x)$.

(c) **[Proved; the argument is classical]** For all real $t$ and $0<u\le\tfrac12$, $\;|\zeta(\tfrac12+u+it)|^{-1}\ll(1+|t|)\,u^{-C/2}$. Hence every zero of $\zeta$ has multiplicity at most $C/2$. Shell($C$) with $C<4$ forces all zeros to be simple, and with $C<6$ it forbids triple zeros.

(d) **[Proved, one reader]** If $k>C/2$ zeros, counted with multiplicity, lie within $r$ of an ordinate $\gamma>0$, then $r\ge c_k(1+\gamma)^{-3/(2k-C)}$.

Items (c) and (d) hold for any method of proof. Cancellation between zeros cannot hide a multiple zero, because (c) is a statement about $1/\zeta$ itself.

**The March window.** **[Proved, one reader]** For $Q_r$ the same argument gives a slightly looser pair: $Q_r(N)\ll(\log N)^C$ implies (ii), and (ii) implies $Q_r(N)\ll(\log N)^{C+1}$.

**Expected truth.** **[Heuristic]** Gonek's conjecture (unpublished; see [Ng04]) says that $M(x)/\big(\sqrt x\,(\log\log\log x)^{5/4}\big)$ has finite nonzero upper and lower limits. If so, Shell($C$) holds for every $C>2$ and fails for $C=2$, and the largest values of $Q_d(N)$ are of size $(\log N)^2(\log\log\log N)^{5/2}$.

## 3. The size of $Q$

### 3.1 Constants

Assume for the definitions that RH holds and all zeros $\rho=\tfrac12+i\gamma$ are simple. Put
$$c_\rho=\frac1{(1+i\gamma)\,\zeta'(\rho)},\qquad\kappa=\sum_\rho|c_\rho|^2,\qquad D=\sum_\rho w(\gamma)\,|c_\rho|^2,$$
$$w(\gamma)=2\int_0^{\log2}\big|e^{i\gamma v}-e^{-v}\big|^2dv+\big|e^{i\gamma\log2}-\tfrac12\big|^2,\qquad\tfrac14\le w(\gamma)\le8\log2+\tfrac94 .$$
Sums run over zeros with both signs of $\gamma$. If RH fails, or a zero is multiple, or the series diverges, set $\kappa=D=+\infty$.

**[Computed, 14 December]** From the first 400 zeros, $\kappa\ge0.028697$ and $D\ge0.116997$. With a tail estimated from the conjecture $J_{-1}(T)\sim3T/\pi^3$, $\kappa\approx0.028982$ and $D\approx0.117961$. The first pair of zeros carries 55% of $\kappa$.

Two hypotheses are used. **(H)**: RH, and $J_{-1}(T)=\sum_{0<\gamma\le T}|\zeta'(\rho)|^{-2}\ll T$. This is the upper-bound half of the Gonek–Hejhal conjecture. **(AP)**: RH, all zeros simple, and the explicit formula for $e^{-u/2}M(e^u)$, truncated at height $T$, approximates it in mean square as $T\to\infty$. By [Ng04, Lemma 10], (H) implies (AP) **[Input]**.

### 3.2 The dyadic block

**Theorem 3.1** (no hypothesis) **[Proved]**. The bound $\sum_{N\le X}Q_d(N)/N\ll(\log X)^3$ holds if and only if $\int_1^XM(t)^2t^{-2}\,dt\ll\log X$. The second statement is the weak Mertens conjecture.

**Theorem 3.2** **[Proved, given Input]**. Under (AP),
$$\sum_{N\le X}\frac{Q_d(N)}N=\frac D3(\log X)^3\,(1+o(1)),\qquad\frac1{\log X}\sum_{N\le X}\frac{Q_d(N)}{N(\log N)^2}\longrightarrow D .$$

**Theorem 3.3** (no hypothesis) **[Proved]**. $\;\limsup_{X\to\infty}(\log X)^{-3}\sum_{N\le X}Q_d(N)/N\ \ge\ D/3$.

So on a dyadic block $Q_d(N)$ is of size $D(\log N)^2$ on logarithmic average, and no hypothesis can make the average smaller. Theorem 3.3 also shows that an average bound of cubic size already forces RH, simple zeros and $\kappa<\infty$. These theorems say nothing about the worst single $N$, which is what Shell is about.

### 3.3 The prefix and the March window

**Theorem 3.4** **[Proved, one reader; given Input]**. Let $I(N)=2\int_1^NB(t)^2t^{-3}\,dt$, the interior part of $Q(0,N)$, and $c=2\kappa/3\approx0.0193$. Under (H), $I(N)=c(\log N)^3(1+o(1))$, and for fixed $0<r<1$
$$Q_r(N)=c\,(1-r^3)(\log N)^3\,(1+o(1))$$
for all $N$ outside a set of finite logarithmic measure (by Gallagher's argument, as in [Ng04, Theorem 1(ii)]). With no hypothesis, $\limsup I(N)/(\log N)^3\ge c$ **[Proved, one reader]**.

**Second-order term.** **[Heuristic]** The mean of $Q_r(N)$ over $N$, in the logarithmic sense, should be
$$\kappa\Big[\tfrac23(1-r^3)V^3+(1+r^2)V^2\Big],\qquad V=\log N.\tag{3.1}$$
The $V^2$ term is the mean square of the two end terms. Corrections of relative size about 1% are dropped. For $r=9/11$ the two coefficients are $0.00874$ and $0.0484$, so at the sizes computed the $V^2$ term is between a fifth and a half of the total.

### 3.4 Numbers

**[Computed, 15 December]** The script `shell_recompute_v01.py` sieves $\mu$ to $630{,}957{,}344$ and evaluates $Q$ from (1.1) in double precision. It was run twice, on two machines, and the printed output was identical apart from timings. It reproduces $M(10^k)$ for $k\le8$ and the value $Q_d(10^7)=86.5777400$ of the 13 December report. For large $N$ it uses a prefix-sum formula, which loses digits when the end term dominates: at $N=6{,}479{,}594$ it differs from the direct sum by $8\times10^{-6}$. The tables are given to three decimals. Version 02 of the script, `shell_recompute_v02.py` of 16 December, repeats the run unchanged and adds two checks: the weak-Mertens range below at every integer $X$, and the exact left end $\lfloor A_1^{9/11}\rfloor$ for Table 1.

**Table 1.** The March window, $A_0=\lfloor X^{0.45}\rfloor$, $A_1=\lfloor X^{0.55}\rfloor$, and the dyadic block at the same endpoint. "Earlier" is the value in [C26] for $X\le10^9$ and the author's later unpublished runs for $X\ge10^{10}$. "Mean" is (3.1).

| $X$ | $A_1$ | $Q(A_0,A_1)$ | Earlier | Mean (3.1) | Ratio | $Q_d(A_1)$ | $Q_d/(\log A_1)^2$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $10^{5}$ | 562 | 6.366 | 6.36 | 4.16 | 1.53 | 6.451 | 0.161 |
| $10^{6}$ | 1,995 | 7.485 | 7.49 | 6.63 | 1.13 | 4.114 | 0.071 |
| $10^{7}$ | 7,079 | 17.425 | 17.42 | 9.89 | 1.76 | 7.317 | 0.093 |
| $10^{8}$ | 25,118 | 10.392 | 10.39 | 14.05 | 0.74 | 4.929 | 0.048 |
| $10^{9}$ | 89,125 | 13.052 | 13.05 | 19.22 | 0.68 | 5.178 | 0.040 |
| $10^{10}$ | 316,227 | 35.247 | 35.25 | 25.51 | 1.38 | 24.485 | 0.153 |
| $10^{11}$ | 1,122,018 | 25.485 | 25.49 | 33.01 | 0.77 | 10.342 | 0.053 |
| $10^{12}$ | 3,981,071 | 31.829 | 31.83 | 41.85 | 0.76 | 17.612 | 0.076 |
| $10^{13}$ | 14,125,375 | 54.542 | 54.54 | 52.11 | 1.05 | 42.111 | 0.155 |
| $10^{14}$ | 50,118,723 | 58.975 | 58.98 | 63.91 | 0.92 | 32.069 | 0.102 |
| $10^{15}$ | 177,827,941 | 81.111 | 81.11 | 77.36 | 1.05 | 35.952 | 0.100 |
| $10^{16}$ | 630,957,344 | 83.632 | 83.63 | 92.57 | 0.90 | 18.346 | 0.045 |

The column $Q(A_0,A_1)$ equals $Q_r(A_1)$ except at $X=10^8$, where $\lfloor A_1^{9/11}\rfloor=3{,}980$ and $Q_r(A_1)=10.678$.

All twelve earlier values are reproduced to within one unit in the last digit given. A single endpoint can sit well above or below the mean, as the ratio column shows, so twelve points cannot test a growth law. Table 2 uses 8,001 values of $N$, spaced evenly in $\log N$ from $10^3$ to $6.3\times10^8$.

**Table 2.** Averages by decade. The last column is the maximum over every $N$ up to $10^7$, and over the grid beyond that, where it is only a lower bound for the true maximum.

| Range of $N$ | Mean of $Q_r(N)/$(3.1) | Mean of $Q_d/(\log N)^2$ | 95th percentile | Largest $Q_d/(\log N)^2$ |
|---|---:|---:|---:|---|
| $10^3$ to $10^4$ | 0.983 | 0.1105 | 0.276 | 0.512 at $N=2{,}837$ |
| $10^4$ to $10^5$ | 1.004 | 0.1114 | 0.279 | 0.570 at $N=48{,}433$ |
| $10^5$ to $10^6$ | 0.986 | 0.1099 | 0.284 | 0.509 at $N=119{,}474$ |
| $10^6$ to $10^7$ | 0.988 | 0.1098 | 0.247 | 0.485 at $N=6{,}479{,}594$ |
| $10^7$ to $10^8$ | 0.999 | 0.1158 | 0.282 | 0.494 (grid) |
| $10^8$ to $6.3\times10^8$ | 0.998 | 0.1116 | 0.275 | 0.499 (grid) |

What the numbers show.

- **March window.** The mean of $Q_r(N)$ divided by (3.1) is $0.993$ over the whole grid, and between $0.98$ and $1.00$ in every decade. No constant was fitted. Single values of the ratio range from $0.47$ to $2.41$.
- **Dyadic block, average.** The decade means of $Q_d/(\log N)^2$ lie between $0.110$ and $0.116$. The limit in Theorem 3.2 is $D\approx0.118$, and the second-order term estimated on 14 December predicts decade means between $0.108$ and $0.114$ in this range **[Heuristic]**. The running average of Theorem 3.2, taken from $N=2$, is $0.1397$ at $10^7$, $0.1367$ at $10^8$ and $0.1345$ at $6.3\times10^8$. It falls slowly towards $D$ because small $N$ weigh heavily in it.
- **Dyadic block, worst case.** The largest value of $Q_d/(\log N)^2$ in each decade stays near $0.5$ from $10^3$ to $6.3\times10^8$, with no upward trend. The largest value of $Q_d/(\log N)^3$ on the grid falls from $0.061$ to $0.026$. In this range the worst endpoints grow like the square of the logarithm, as Shell with $C$ just above 2 would have it. A finite range cannot show a triple logarithm.
- **Prefix.** $I(N)/(\log N)^3=0.01955$ at $N=6.3\times10^8$, against $c=0.01932$.
- **Weak Mertens.** $\int_1^XM(t)^2t^{-2}\,dt-\beta\log X$ stays between $1.2537$ and $1.2666$ for $10^4\le X\le6.3\times10^8$, with $\beta=\sum_\rho|\rho\,\zeta'(\rho)|^{-2}\approx0.02905$. It was evaluated at every integer $X$ with $\beta=0.029052$. The minimum $1.25375$ is at $X=29{,}950{,}238$ and the maximum $1.26658$ at $X=234{,}822{,}513$; on $10^4\le X\le10^7$ the range is $[1.2548,1.2662]$. Version 02 of this note gave $[1.2607,1.2641]$, read off at $X=10^4,\dots,10^8$ and $6.3\times10^8$ only.

Finite computation proves no asymptotic statement. It does show that the constants, the normalisations and the two windows fit together with nothing adjusted.

## 4. What the conjecture follows from

### 4.1 From standard conjectures

**Proposition 4.1** **[Input, with Theorem 2.1]**. Under (H), $M(x)\ll\sqrt x\,(\log x)^{3/2}$ [Ng04, Theorem 1], so Shell(5) holds. Under Gonek's conjecture for $M(x)$, Shell($C$) holds for every $C>2$.

So the Shell conjecture is a consequence of RH together with the standard conjecture on $J_{-1}(T)$. The work is to get it from less.

### 4.2 From RH and a count of close zeros

Assume RH. Write $G(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)$ and $\xi=G\zeta=\xi(0)\prod_{\rho'}(1-s/\rho')$, the Hadamard product over all nontrivial zeros, counted with multiplicity and taken in conjugate pairs. For a zero $\rho=\tfrac12+i\gamma$ of multiplicity $m$ and $r>0$ define $V_r(\gamma)$ by
$$\frac1{V_r(\gamma)}=\frac{|\xi(0)|}{|\rho|\,|G(\rho)|}\,\prod_{\rho'}{}^{*}\,\frac{\max(|\rho-\rho'|,\,r)}{|\rho'|},$$
where $\prod^*$ omits one copy of $\rho$. If $\rho$ is simple and no other zero lies within $r$ of it, every maximum is $|\rho-\rho'|$ and the right side is the Hadamard product for $|\zeta'(\rho)|$. In general each factor $|\rho-\rho'|<r$ is replaced by $r$. Equivalently
$$V_r(\gamma)=\frac{m!}{r^{m-1}|\zeta^{(m)}(\rho)|}\prod_{0<|\gamma-\gamma'|<r}\frac{|\gamma-\gamma'|}{r},$$
with the product over the other zeros within $r$, counted with multiplicity. For an isolated simple zero $V_r(\gamma)=1/|\zeta'(\rho)|$. Put
$$W(Y)=\sum_{0<\gamma\le e^Y}\frac{V_{1/Y}(\gamma)}{1+\gamma},$$
the sum over distinct ordinates, each counted once whatever its multiplicity. Multiplicities enter only through $V_r$.

**Theorem 4.2** **[Proved]**. Assume RH, and nothing about simplicity or spacing. Then $e^{-Y/2}|M(e^Y)|\ll1+W(Y)$. So $W(Y)\ll Y^{B}$ implies Shell($2B+2$).

**Theorem 4.3** **[Proved, given Input]**. Assume RH. Let $D_3(Y)$ be the part of the sum $W(Y)$ over ordinates $\gamma\le e^{Y/2}$ that have at least three zeros, counted with multiplicity and including the centre, within $2/Y$. Then
$$W(Y)\ll Y^{5/4}+\sum_{j\ge0}2^j\,D_3(Y/2^j).$$
The input is the discrete half of Sun's theorem [Sun26, Theorem 1.1]: under RH, for fixed $c>0$, large $T$ and $c/\log T\le\delta\le\tfrac12$, $\sum_{T<\gamma\le2T}|\zeta(\tfrac12+\delta+i\gamma)|^{-1}\ll_c T\log T\,\delta^{-1/4}$, the zeros being counted with multiplicity.

So a lone zero and a close pair cost nothing beyond $Y^{5/4}$, which is Shell(9/2), that is $M(x)\ll\sqrt x(\log x)^{5/4}$. This is why $9/2$ is the natural target of the method. Only groups of at least three zeros within about $1/\log x$ of each other remain.

**Corollary 4.4** **[Proved, given Input]**. Assume RH. If every window of length $c/\log T$ at height $T\ge T_0$ holds at most $K$ zeros, then Shell($C$) holds with $C=2\max(\tfrac54,K-1,m_0-1)+2$, where $m_0$ is the largest multiplicity below $T_0$. The hypothesis is expected to be false for every fixed $K$.

**Proposition 4.5** **[Calculation]**. Let $D_{3,H}(Y)$ be the part of $D_3(Y)$ from one dyadic range $T<\gamma\le2T$, $H=\log T\le Y/2$. Suppose that for some $\theta>3/4$
$$D_{3,H}(Y)\ll H^{1/4}\,(Y/H)^{2-\theta}\qquad\text{uniformly in }H\text{ and }Y\ge2H.\tag{TR}$$
Then, under RH and Sun's theorem, Shell(9/2) holds. The trivial bound is $\theta=0$. The random-matrix model, in which three zeros lie within $\varepsilon$ mean spacings with density about $\varepsilon^{8}$, suggests $\theta=8$ **[Heuristic]**. So the gap between what is proved and what is needed is the gap between $0$ and $3/4$, on a scale where $8$ is expected.

### 4.3 On average

Theorems 3.1 to 3.4 are the average form: under (H) or (AP) the cubic average bound holds with its exact constant, and under (H) the wide-window form holds for almost all endpoints.

### 4.4 What the three levels look like together

| Assumption | Conclusion for $|M(x)|/\sqrt x$ | Shell $C$ | Status |
|---|---|---|---|
| RH | $\exp\big(C\sqrt{\log x}/\log\log x\big)$ | none | [LZQS26] |
| RH | $\exp\big(3.73\sqrt{\log x}/(\log\log x)^{3/2}\big)$, large $x$ | none | [C26b] |
| RH, [Sun26] and (TR) with $\theta>3/4$ | $(\log x)^{5/4}$ | $9/2$ | Prop. 4.5 |
| RH and $J_{-1}(T)\ll T$ | $(\log x)^{3/2}$ | $5$ | [Ng04] |
| Gonek's conjecture | $(\log\log\log x)^{5/4}$ | every $C>2$ | conjecture |

### 4.5 A by-product for $M(x)$

The December work on close zeros led to two companion preprints. The first [C26b] proves, under RH alone,
$$|M(x)|\le\sqrt x\,\exp\Big((C_*+o(1))\frac{\sqrt{\log x}}{(\log\log x)^{3/2}}\Big),\qquad C_*=3.72945314\ldots,$$
which improves the exponent of [LZQS26] by a factor $(\log\log x)^{1/2}$. Its new input is a moment bound for Dirichlet polynomials over primes beyond the length of the integration range, proved by counting close products of primes. The second [C26c] proves a power saving for the additive energy of very smooth numbers. This removes an assumption of GRH for Dirichlet $L$-functions that an earlier version of [C26b] needed. By Theorem 2.1 and summation by parts,
$$Q_d(N)\le\exp\Big((2C_*+o(1))\frac{\sqrt{\log N}}{(\log\log N)^{3/2}}\Big)\qquad[\text{C26b, Corollary B.3}].$$
Neither paper has been peer reviewed. Both are checked in Lean 4 conditionally on named external results, and each states which. The Lean code is at <https://github.com/reggiec1000/CC-Mertens-Close-Products>. In Shell terms these bounds are far from any power of $\log x$. They are progress on the Mertens function, not on the Shell conjecture.

## 5. The obstruction

**What is missing.** A proof must show that tight groups of zeros are rare. Nothing of this kind is proved, even for pairs: it is not known that almost all zeros are simple. The missing estimate has two halves.

- *Weight.* A negative moment of $\zeta$ of order above $\tfrac12$ at the scale of the mean spacing. Known under RH: order below $\tfrac12$ [BFH26], and order exactly $\tfrac12$ ([Sun26]; the continuous half also in [LZQS26]) **[Input]**.
- *Position.* A bound such as (TR) on groups of three or more zeros far tighter than the mean spacing.

**Why the known tools stop.**

1. **Blindness** **[Proved, one reader; for real point sets]**. Collapse a group of $k$ points of diameter far below $c/\log T$ to a single $k$-fold point. Every quantity built from values of $\xi$ at distance at least $c/\log T$ from the critical line changes by a bounded factor only. So no input taken at a fixed multiple of the mean spacing can tell a tight triple from a triple zero. Sun's theorem at fixed $c$ is such an input.
2. **Length.** Sums over primes up to $T^{\theta}$ resolve zeros at height $T$ only down to about $1/(\theta\log T)$ **[Classical]**. Mean values of Dirichlet polynomials are available up to length about $T$. In Sun's proof that is exactly enough for order $\tfrac12$ and no more **[Calculation: a reading of the proof in [Sun26], not a statement of that paper]**.
3. **Size of the signal** **[Calculation]**. On the integer side a multiple zero changes prime counts by a relative amount $X^{-1/2+o(1)}$. No known arithmetic method resolves that.

**Two cautions.**

- "Zeros are never very close" is expected to be false. Rare pairs with $1/|\zeta'(\rho)|\gg\gamma^{1/3-\varepsilon}$ are predicted by Gonek (unpublished; see [HLZ22]). A proof has to be about rarity.
- Bounded multiplicity, which Corollary 2.2(c) shows to be necessary, is itself open. Under RH the best bound known for the multiplicity of a zero at height $\gamma$ is of order $\log\gamma/\log\log\gamma$ **[Classical]**.

**Exact restatements found, which add no information.** They are recorded so that they are not rediscovered.

- *Simple-zeros test* **[Proved, one reader]**. Assume RH. Let $\Lambda_2=\Lambda\log+\Lambda*\Lambda$, which counts primes and pairs of primes together, let $E_2(x)=\sum_{n\le x}\Lambda_2(n)-2x\log x+2(1+\gamma_0)x$ with $\gamma_0$ Euler's constant, and $G(X)=\int_1^XE_2(x)^2x^{-2}\,dx$. Then $G(X)\ll(\log X)^3$ always, and $G(X)=o((\log X)^3)$ if and only if every zero is simple. At a zero of multiplicity $m$ the term $x^{\rho}\log x/\rho$ enters the prime count with coefficient $-m$ and the pair count with $+m^2$, and the total $m(m-1)$ vanishes exactly when $m=1$. With triples of primes the total is $-m(m-1)(m-2)$, which detects triple zeros. The literature has not been searched for this test.
- *Integer-side identities* (GPT, 15 December; each audited and found correct): a deletion of the most crowded centres at two scales, a variance identity for adjacent windows, an exact Möbius identity for a split by greatest common divisor, and a Fourier form over coprime pairs. None bounds the contribution of triples.

**Routes tried and closed** (details in the 14 December summary): Stepanov-type arguments applied to $\Lambda_2$; primes in progressions beyond $\sqrt x$; averaged correlations of $\Lambda_2$; the de Bruijn–Newman heat flow, which only gives lower bounds here; positivity arguments with other zeta functions; Sun's method at smaller shifts, which reaches only a factor $\log\log\log T$ below the spacing; Sun's method at order above $\tfrac12$. On 16 December, pairing Möbius values of opposite sign in short intervals: the pairings reproduce the known almost-all short-interval theorem for $\mu$ and do not bound the unrestricted sum.

## 6. Open problems

1. Prove (TR) for some $\theta>0$, even on average over $H$, or prove its analogue for pairs. Either would be the first theorem showing that close zeros are rare.
2. Prove $J_{-1}(T)\ll T(\log T)^{A}$ under RH for some $A$. By the computation behind Proposition 4.1 this should give Shell($5+A$) **[Heuristic]**.
3. Does the weak Mertens conjecture alone imply (AP)? If so, the average asymptotic of Theorem 3.2 is equivalent to its own upper bound.
4. Find an unconditional lower bound for $Q_r(N)$ of cubic size, to match Theorem 3.4.
5. [C26, §5.3] proposes smooth weights in place of the sharp block. With a smooth weight the end term of (1.1) disappears, and the end term is what carries the pointwise strength in Theorem 2.1. What is the smooth-weight conjecture equivalent to?
6. Prove (3.1), including its second-order term, under (H).

## 7. Corrections and updates to [C26]

1. **Growth of $Q$.** [C26] reports $Q(A)\approx3.2\log A$ and $Q(A)=O(\log A)$ (§1.3, Remarks 4.9 and 4.11). On the window used for those tables the growth is cubic, with mean (3.1). Over $10^5\le X\le10^{16}$ the ratio $Q_r/\log A_1$ rises from $1.0$ to $4.1$. On the dyadic block of the conjecture the growth is quadratic. The conjecture itself, which asks for some finite $C$, is not affected.
2. **The end term.** [C26, Remark 4.9] describes the end term $S(A_1)^2/A_1^2$ as bounded. Its mean should grow like $\kappa(\log A_1)^2$ **[Heuristic]**, and it carries the full pointwise strength of the conjecture (Theorem 2.1). At $X=10^{15}$ it equals $22.8$ **[Computed]**.
3. **Gonek's conjecture.** [C26] quotes it with $(\log\log x)^{5/4}$. The conjecture has three logarithms: $(\log\log\log x)^{5/4}$ [Ng04].
4. **The window.** The conjecture is stated for the dyadic block, and the tables use $(X^{0.45},X^{0.55}]$. Both are covered in §§2 and 3.
5. **The Mertens exponent.** [C26, Remark 4.11] notes that Shell implies $M(x)\ll\sqrt x(\log x)^{C'}$. The exact relation is $C'=C/2-1$, and it is an equivalence.
6. **"Strictly stronger than RH."** Confirmed, and made quantitative by Corollary 2.2: Shell bounds the multiplicity of every zero, which RH does not.

## 8. AI assistance

Craig Colenso posed the conjecture in [C26] and directed this work. The results of §§2–5 were developed, checked and written up with three AI systems, GPT (OpenAI), Claude (Anthropic) and Gemini (Google), which also checked each other's work. GPT wrote the Lean checks mentioned in §2 and described in the companion papers. The author reviewed the content and is responsible for the note.

No systematic literature search has been made for §§2 and 3. They carry standard arguments ([Ti86, §14]; [Ng04]) over from $1/\zeta$ to $\zeta'/\zeta^2$, and no novelty is claimed for them.

## References

- [C26] C. Colenso, *Compressing the Riemann Hypothesis into a single quadratic form*, preprint, Zenodo, 9 March 2026. doi:10.5281/zenodo.18923113.
- [C26b] C. Colenso, *Moments beyond length $T$ by counting close prime products, and a bound for the Mertens function*, preprint, version 1.0.1, Zenodo, 16 December 2026. doi:10.5281/zenodo.25299932.
- [C26c] C. Colenso, *Additive energy of product sets and of very smooth numbers*, preprint, version 1.0.1, Zenodo, 16 December 2026. doi:10.5281/zenodo.25300101.
- [Ng04] N. Ng, *The distribution of the summatory function of the Möbius function*, Proc. London Math. Soc. 89 (2004), 361–389. doi:10.1112/S0024611504014741. arXiv:math/0310381. Read through a rendering of the arXiv version; Theorem 1 and Lemma 10 not yet checked against the published PDF.
- [Ti86] E. C. Titchmarsh, *The Theory of the Riemann Zeta-function*, 2nd ed., Oxford University Press, 1986, Chapter 14. Cited from memory.
- [Sun26] Y. Sun, *Critical $k=\tfrac12$ negative moments and endpoint large deviations of $\zeta(s)$ down to the zero-spacing scale under the Riemann hypothesis*, preprint, 11 December 2026, hexagonmath.org/pdf/2612.01608v1. Statement and Lean files read; not compiled.
- [LZQS26] Z. Luo, J. Zhang, Q. Qu, X. Song and collaborators, *Critical-endpoint negative moments of the Riemann zeta-function and Dirichlet L-functions under RH and GRH, with improved bounds for M(x) and L(x)*, preprint, 9 December 2026, github.com/Visio-Vanitas/neg-moments-grh. Introduction read.
- [BFH26] H. M. Bui, A. Florea, A. Heycock, *Small values of the Riemann zeta-function near the critical line*, preprint, arXiv:2610.27591. Not read in full.
- [HLZ22] W. Heap, J. Li, J. Zhao, *Lower bounds for discrete negative moments of the Riemann zeta function*, Algebra Number Theory 16 (2022), 1589–1625. doi:10.2140/ant.2022.16.1589. Introduction read.

## Appendix A. Where the proofs and data are

Working notes are in the author's private repository `RH_Nov`, folder `research/Shell_Conjecture/`, and are available from the author on request.

- **Theorems 3.1 to 3.3; constants $\kappa$, $D$, $\beta$.** `2026_12_14_Claude_Findings_v01/Shell_Average_Theorem_Audit_v01.md`
- **Theorem 3.4.** `2026_12_14_Claude_Findings_v01/Shell_Interior_Cubic_Law_v02.md`
- **Theorems 4.2 to 4.4, Corollary 2.2(c) and (d), blindness.** `2026_12_14_Claude_Full_Shell_v13/Full_Shell_Lead_v01.md` and `2026_12_14_Claude_Handover_v12/`
- **Proposition 4.5.** `2026_12_15_Claude_Review_v23/Brainstorm_Q2_Q4_v01.md`, §2.3
- **Simple-zeros test.** `2026_12_14_Claude_Full_Shell_v13/Simple_Zeros_Test_v03.md`
- **Sun's theorem as an input.** `2026_12_14_Claude_Full_Shell_v13/Sun_Preprint_Read_v01.md`
- **Routes closed; summary of 14 December.** `SUMMARY_2026-12-14_Claude_v02.md`
- **Integer-side identities and their audits.** Folders `2026_12_15_Codex_*` (v22 to v26) and `2026_12_15_Claude_Review_v22` to `_v26`
- **Pairing of Möbius signs (16 December).** `2026_12_15_Claude_Review_v31_v33/Audit_v31_v33_Four_Questions_v01.md`
- **Companion papers.** [C26b] and [C26c], with their sources, at <https://github.com/reggiec1000/CC-Mertens-Close-Products> (folders `paper1/` and `paper2/`)
- **Lean, finite form of Theorem 2.1.** <https://github.com/reggiec1000/CC-Mertens-Close-Products>, file `lean/analysis/ShellAnalysis/Shell07.lean`, theorem `shellQ_of_mertens`
- **Tables 1 and 2, weak Mertens.** This folder: `shell_recompute_v01.py` with `shell_recompute_v01_output.txt` and `shell_recompute_v01.json` (15 December), and `shell_recompute_v02.py` with `shell_recompute_v02_output.txt` and `shell_recompute_v02.json` (16 December)
- **Figure 1 and its check of (1.2).** This folder: `shell_spiral_v01.py` with `shell_spiral_v01_output.txt` (16 December)

## Appendix B. The picture behind the name

The second form of (1.2) can be drawn. For a block $a<k\le b$ put
$$D(t)=\sum_{a<k\le b}\frac{\mu(k)\log k}{k^{1/2+it}},\qquad z(t)=\frac{D(t)}{1+it}.$$
Then $|z(t)|^2=|D(t)|^2/(1+t^2)$, so (1.2) reads
$$Q(a,b)=\frac1\pi\int_{-\infty}^{\infty}|z(t)|^2\,dt .$$
The coefficients of $D$ are real, so $z(-t)$ is the complex conjugate of $z(t)$, and the curve for $t<0$ is the mirror image of the curve for $t>0$ in the real axis. As $t$ grows, each term $k^{-it}$ turns at speed $\log k$, between $\log a$ and $\log b$, so $D(t)$ keeps turning, while the factor $1/(1+it)$ shrinks it. At first the terms turn almost together and the curve makes clean loops; as $t$ grows they fall out of step, and the loops crowd in towards $0$. The curve winds in like a shell (Figure 1). In these terms, $Q$ is $1/\pi$ times the integral of the squared distance from $0$ along the whole curve, and the Shell conjecture says that this integral grows at most like a power of $\log b$.

**[Computed, 16 December]** For $a=5000$ and $b=10^4$, the sum (1.1) gives $Q=7.8521$. The right side, computed as $\frac1\pi\int_{|t|\le200}|z(t)|^2\,dt$ plus the mean value $\sum_{a<k\le b}\mu(k)^2(\log k)^2/k=33.13$ of $|D(t)|^2$ times $\frac1\pi\int_{|t|>200}dt/(1+t^2)$ for the rest, gives $7.8506$. The two agree to $0.02\%$.

Figure 1 illustrates (1.2). It is not evidence for the conjecture. The chart that suggested the name was not included in [C26], and Figure 1 was drawn from (1.2) in December 2026.

![The curve $z(t)=D(t)/(1+it)$ for the block $5000<k\le10^4$ and $0\le t\le40$, coloured by $t$. It starts at $z(0)=D(0)\approx-2.41$ and winds in towards $0$, marked $+$. By (1.2), $Q(5000,10^4)$ is $1/\pi$ times the integral of $|z(t)|^2$ over the whole real line.](shell_spiral_v01.pdf)
