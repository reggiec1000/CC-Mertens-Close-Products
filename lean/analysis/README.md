# Mathlib checks for both papers

The current targets are [Paper 1 v0.8.15](../../papers/Paper1_Mertens_Close_Products/CC-Mertens-Close-Products_v0.8.15.tex) and [Paper 2 v0.7](../../papers/Paper2_Additive_Energy/CC-Additive-Energy-Smooth-Numbers_v0.7.tex). Version suffixes identify when an argument first appeared. Names below are in the `ShellAnalysis` namespace.

## Paper 2

Run `./lean/analysis/check-paper2.sh` from the repository root. It uses the same Mathlib checkout as `./lean/analysis/check.sh`, which also runs the Paper 2 checks. Both rebuild the imported project modules with warnings treated as errors. The [tests](TestsPaper2.lean) include a product with a repeated representation, the 19 ordered additive quadruples of $\{1,2,3\}$ and the four solutions of $4d=8\pmod{12}$.

**Lemma 2.4 without additional hypotheses.** [`Paper2.smooth_count_full`](ShellAnalysis/Paper2Wide.lean) takes $X\to\infty$, eventually positive $P$ with $\log P/\log\log X\to k>1$, $\alpha=1-1/k$ and fixed $C\ge1$. For every $\epsilon>0$ it proves all three estimates eventually.
$$
X^{\alpha-\epsilon}\le\Psi(X,P)\le X^{\alpha+\epsilon},\qquad
\Psi(U,P)\le U^\alpha X^\epsilon\quad(1\le U\le X^C),\qquad
\sum_{n\in S(X^C,P)}n^{-\alpha}\le X^\epsilon.
$$
The [lower bound](ShellAnalysis/Paper2WideLower.lean) counts prime tuples using Chebyshev’s estimate. For the upper bound, [Paper2WideEuler](ShellAnalysis/Paper2WideEuler.lean) uses $\sum_{p\le P}1/p\le\log P$. [Paper2WideUpper](ShellAnalysis/Paper2WideUpper.lean) absorbs that logarithm by shifting the exponent in the Euler product. [Paper2WideRankin](ShellAnalysis/Paper2WideRankin.lean) bounds the weighted sum by a finite product. [Paper2WideCount](ShellAnalysis/Paper2WideCount.lean) allows the comparison exponent to vary by $\epsilon/(2C+1)$ from $1-\log\log X/\log P$ and [Paper2WideLimit](ShellAnalysis/Paper2WideLimit.lean) applies this on a single compact interval containing the tail of the limit.

**Theorem 1 from one external input.** [`Paper2.product_sets`](ShellAnalysis/Paper2Products.lean) proves the product-set bound for every $0<\sigma<1$, $K>1+\sigma$ and $\beta>0$, assuming [`Paper2.Bourgain`](ShellAnalysis/Paper2Bourgain.lean). This is [Bourgain’s Theorem 1 (2007), p. 350](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2007.01.019.pdf#page=2), stated as an argument to the Lean theorem. Its proof is external. The specialization `product_estimate` proves [`ProductEstimate`](ShellAnalysis/Paper2Data.lean) with $\sigma=1/8$, $K=8$, $\beta=1/3$.

**Theorem 2 over the full range.** [`divisor_closed_full`](ShellAnalysis/Paper2WideDivisor.lean) gives the two positive constants for each $0<\alpha<1$ assuming only `Bourgain`. The proof also gives a uniform version, `divisor_closed_uniform`. For $0<t\le1/2$ the saving, counting tolerance and size threshold are fixed before choosing $\alpha\in[t,1-t]$. [Paper2WideBand](ShellAnalysis/Paper2WideBand.lean) uses $\sigma=t/4$, $K=4/t$ and $\beta=t$ in Theorem 1. [Paper2WideFactors](ShellAnalysis/Paper2WideFactors.lean) controls multiples by division. This quantitative proof replaces the paper’s sequence of counterexamples with one sufficiently small positive tolerance.

**Corollary 3 over the full range.** [`corollary3_full`](ShellAnalysis/Paper2WideCorollary.lean) chooses one saving for all $\ell\le\log P/\log\log X\le u$, where $1<\ell\le u$, and for every subset of $S(X,P)$. [Paper2WideRange](ShellAnalysis/Paper2WideRange.lean) fixes $t$ before the divisor loss is chosen. [Paper2Smooth](ShellAnalysis/Paper2Smooth.lean) proves divisor closure and gives a divisor near $\sqrt X$. [`corollary3_compact`](ShellAnalysis/Paper2Wide.lean) applies the same conclusion to any compact subset of $(1,\infty)$. The only external hypothesis for both energy conclusions is `Bourgain`.

The [tests](TestsPaper2.lean) check Theorem 2 in square-root notation, the full compact-set statement and the interval $[11/10,12]$ with one saving. They check all three estimates of Lemma 2.4 at $k=5/4$, $C=4$, without Bourgain.

The [application to Paper 1](ShellAnalysis/Paper2.lean) takes only `Bourgain` as a hypothesis.

- `divisor_of_bourgain` uses [`divisor_closed`](ShellAnalysis/Paper2Divisor.lean) to prove Theorem 2 uniformly for $1/3\le\alpha\le2/3$. [Paper2Factors](ShellAnalysis/Paper2Factors.lean) covers the large elements by products. [Paper2Energy](ShellAnalysis/Paper2Energy.lean) bounds the energy lost on removing $r$ elements of a set $A$ by $4r|A|^2$, by solving for one coordinate.
- `energy_of_bourgain` gives Corollary 3 for $3/2\le \log P/\log\log X\le 3$, including every subset. `smooth_of_bourgain` combines this with the smooth count to supply `V08.SmoothInput`.
- `paper1_character_of_bourgain` and `paper1_critical_of_bourgain` give Paper 1 Proposition 3.1 and the cancellation sum of §4.2. The saving and height threshold are uniform in the cutoff and prime subset. Neither RH nor GRH is used here.

### Theorem 1, §3.1

[`high_energy_modulus`](ShellAnalysis/Paper2Selection.lean) starts with the sizes and multiples hypothesis of Theorem 1 and the reverse energy inequality. It works for every $0<\sigma<1$, $K>1+\sigma$ and $\beta>0$. For any requested loss $N^\epsilon$, the proof uses $\delta=\epsilon/292$ in the multiples and energy bounds. All thresholds are independent of the factor sets $B,C$.

1. [Popular sums](ShellAnalysis/Paper2Popular.lean), [common neighbours](ShellAnalysis/Paper2Common.lean) and [four-edge paths](ShellAnalysis/Paper2Paths.lean) give a bound on the number of distinct differences. [Paper2Difference](ShellAnalysis/Paper2Difference.lean) uses Mathlib’s Plünnecke–Ruzsa theorem on the integer lift to pass to sums. Together they prove [`bsg72`](ShellAnalysis/Paper2BSG.lean), the needed form of Balog–Szemerédi–Gowers on finite subsets of the natural numbers. If $L\ge2$ and $E_+(S)\ge |S|^3/L$, a subset $A$ has $|A|\ge |S|/L^{72}$ and $|A+A|\le |A|L^{72}$. Only a polynomial loss matters here.
2. [Paper2Dense](ShellAnalysis/Paper2Dense.lean) checks the conversion from energy on scale $N|C|$ to the density of $A$. [Paper2Triple](ShellAnalysis/Paper2Triple.lean) uses Mathlib to bound $|3A|$. Neither additive combinatorics theorem remains an assumption in `high_energy_modulus`.
3. [Paper2Edges](ShellAnalysis/Paper2Edges.lean) chooses one factorization per distinct product. [Paper2DivisorLimit](ShellAnalysis/Paper2DivisorLimit.lean) bounds divisor counts uniformly, and [Paper2OffDiag](ShellAnalysis/Paper2OffDiag.lean) controls nonzero differences. [Paper2Average](ShellAnalysis/Paper2Average.lean) counts the diagonal separately and chooses a heavy vertex.
4. [`GoodModulus`](ShellAnalysis/Paper2Modulus.lean) records one graph and **one modulus** $q_0\in B$ of degree at least $|A|/(2N)$. Both gcd sums and the congruence count hold for that same $q_0$. The finite loss $12R^3$ with $R=N^{\epsilon/4}$ is absorbed by $N^\epsilon$ for large $N$.

The high-energy premise is the starting point of the contradiction in the paper. Section 3.1 constructs a set and a modulus from that premise. It does not rule the premise out. The [regression test](TestsPaper2.lean) extracts all three estimates together and checks the lower bound for the actual number of products at the chosen modulus. It also checks the diagonal on small examples.

### Theorem 1, §3.2

[`high_energy_sets`](ShellAnalysis/Paper2Section32.lean) starts from the factor hypotheses and the reverse energy inequality, as in §3.1. For each $\epsilon>0$ it chooses an input exponent $\delta>0$ before $N,B,C$. It constructs one $q_0\in B$, a divisor $q\mid q_0$, a unit $u$ and sets $E,F,D$ in $\mathbb Z/q\mathbb Z$. No assumption on expansion is needed here.

Write $W=N^{\epsilon/2}$ and $\lambda=\min(\beta,\sigma/(2K))$. The [`InitialSets` statement](ShellAnalysis/Paper2Construction.lean) records all the bounds together.

- $N^{1+\sigma}/W\le q\le N^K$, with the gcd moment on $B$ controlled at the original modulus. The congruent-pair count on $B$ at the quotient modulus is at most $WN$.
- $F\subset E$ consists of residues lifted from $B$ and multiplied by $u$. It has at least $N/W$ elements, while $|E+E|\le WN$ and $|3E-2E|\le W|E|$.
- $D$ is nonempty and consists of units. Every $d\in D$ satisfies $|E\cap dE|\ge N/W$ and $|E+dE|\le N^{1+\epsilon}$. For **every** divisor $z\mid q$, the image of $D$ modulo $z$ has at least $z^\lambda/W$ elements.

[Rows](ShellAnalysis/Paper2Rows.lean) and [Neighbours](ShellAnalysis/Paper2Neighbours.lean) select a common gcd class and a row sharing many neighbours with many other rows. [Refinement](ShellAnalysis/Paper2Refinement.lean) bounds the congruent-pair count after dividing the modulus. [Quotient](ShellAnalysis/Paper2Quotient.lean) gives a direct bound on the number of distinct residues retained. [Residues](ShellAnalysis/Paper2Residues.lean) constructs the sets from the actual edges. [Translate](ShellAnalysis/Paper2Translate.lean) injects translates into $3A$, and [Projection](ShellAnalysis/Paper2Projection.lean) uses the original gcd sum to control collisions modulo $z$. [RowBounds](ShellAnalysis/Paper2RowBounds.lean) and [Overlap](ShellAnalysis/Paper2Overlap.lean) track the losses, including Plünnecke–Ruzsa for $3E-2E$.

The [tests](TestsPaper2.lean) extract the bounds from the high-energy premise without assuming any of the constructed data. They also check an example where passing from modulus 6 to 3 doubles the congruent-pair count, attaining the factor $g=2$ in the refinement estimate.

### Theorem 1, §§3.3–3.4

1. [Reduction](ShellAnalysis/Paper2Reduction.lean) identifies the projection counts with the images under the quotient ring maps. [Thresholds](ShellAnalysis/Paper2Thresholds.lean) gives the strict lower bounds required by Bourgain. [`growth_plan`](ShellAnalysis/Paper2Bourgain.lean) fixes an iteration count before the modulus or the loss tolerance is chosen.
2. [`high_energy_growth`](ShellAnalysis/Paper2Section33.lean) uses the [cost recurrence](ShellAnalysis/Paper2Iteration.lean) and the [dilation bounds](ShellAnalysis/Paper2Dilations.lean). For any prescribed $\delta>0$, at least $q^{1-\sigma/(4K)}$ multipliers $d$ satisfy $|F+dF|\le N^{1+\delta}$ for the same $F$.
3. [`GrownSets.impossible`](ShellAnalysis/Paper2Products.lean) uses the [collision count](ShellAnalysis/Paper2Collision.lean), including nonunits, and the [two strict margins](ShellAnalysis/Paper2Modular.lean). Taking $\delta=\min(\sigma/16,\sigma\lambda/32)$ makes each contribution less than half the required total. The same positive exponent works for $\eta$ and $\rho$ in Theorem 1.

The [regression test](TestsPaper2.lean) states the result with a natural threshold fixed before $B,C$, $N=|B|$, $H=|C|$ and the actual set of distinct products. It also tests reduction from modulus 12 to 3 and derives the application from `Bourgain`.

### Theorem 4, §5

[`Paper2.local_mean_square`](ShellAnalysis/Paper2Local.lean) proves the local mean square for every fixed $k>1$ without Bourgain or any additional analytic input. For $X\to\infty$ and eventually positive $P$ with $\log P/\log\log X\to k$, write $\alpha=1-1/k$. For every $\epsilon>0$ the following bound holds eventually, uniformly for $1\le A\le R\le8\sqrt X$ and all $|c_n|\le1$.

$$
\sum_{A/2<q\le A}\ \sum_{\substack{0\le a<q\\(a,q)=1}}
\int_{-2R/(AX)}^{2R/(AX)}\left|\sum_{n\in S(X,P)}
c_n e^{2\pi i n(a/q+t)}\right|^2\,dt
\le X^{2\alpha-1+\epsilon}(AR)^{1-\alpha}.
$$

1. [Definitions](ShellAnalysis/Paper2LocalData.lean) index the arcs by $(q,a)$. The [tests](TestsPaper2.lean) expand the Fourier integral and check that $A=1$ gives exactly $(1,0)$.
2. [Stopping](ShellAnalysis/Paper2LocalStop.lean) selects the first product $m$ of initial prime factors with $m/(m,q)\ge B=X/(AR)$. The [exact split](ShellAnalysis/Paper2LocalSplit.lean) bounds the number of terms that never cross and constructs a cofactor list independent of $q$. In the test with $n=12$, $q=6$ and $B=2$, the rule stops at $m=4$. The cofactor 3 is allowed even though it divides $q$.
3. [Cauchy–Schwarz](ShellAnalysis/Paper2LocalPoint.lean) over pairs $(g,u)$ with $m=gu$ and $g=(m,q)$ costs at most $\tau(q)$ times the number of possible $u$. [Integration](ShellAnalysis/Paper2LocalSum.lean) keeps the restriction $(u,q/g)=1$.
4. [Overlap](ShellAnalysis/Paper2LocalOverlap.lean) bounds the number of reduced centers in an interval and their multiplicities. The [radius estimate](ShellAnalysis/Paper2LocalRadius.lean), [change of variables](ShellAnalysis/Paper2LocalIntegral.lean) and [Parseval calculation](ShellAnalysis/Paper2LocalParseval.lean) cover the dilated intervals by whole periods. This costs an extra factor $P+64$ compared with the circle argument in the paper.
5. [Summing the rows](ShellAnalysis/Paper2LocalRows.lean) uses Lemma 2.4 with $C=2$. The [uniform estimates](ShellAnalysis/Paper2LocalLimit.lean) and [final comparison](ShellAnalysis/Paper2LocalPowers.lean) absorb all losses into $X^\epsilon$.

### Theorem 5, §6

[`Paper2.pointwise_bound`](ShellAnalysis/Paper2Point.lean) gives both estimates for $k>2$, with $\alpha=1-1/k$ and the same cutoff limit as in Theorem 4. The threshold is uniform in $a\in\mathbb Z$, $q\ge1$ with $(a,q)=1$, $\xi\in\mathbb R$ and multiplicative coefficients of modulus at most one. Put $Q=q(1+X|\xi|)\le3\sqrt X$. For any $\epsilon>0$ and sufficiently large $X$,

$$
|F_c(a/q+\xi)|\le
\min\left(X^{\alpha+\epsilon}Q^{1/2-\alpha},
\Psi(X,P)Q^{-(k-2)/(2k)}X^\epsilon\right).
$$

1. [The split](ShellAnalysis/Paper2FactorPairs.lean) uses the first product $d$ of ordered prime factors reaching $Q/P$, including equality. [Grouping](ShellAnalysis/Paper2FactorRange.lean) by $p=P^+(d)$ and $s=v_p(d)$ suffices. For $n=dm$, [the coefficient identity](ShellAnalysis/Paper2FactorOrder.lean) is $c(dm)=c(d/p^s)c(p^s m)$. All primes in $d/p^s$ are below $p$ and all primes in $p^s m$ are at least $p$. This works even when $p$ also divides $m$.
2. [The arc count](ShellAnalysis/Paper2PhaseArc.lean) groups the integers by the lift $am-qj$, the gcd with $q$, and a smooth divisor. [Spacing](ShellAnalysis/Paper2PhaseFiber.lean) uses the length of the full range together with the phase constraint, covering $\xi=0$ as well.
3. [The bilinear estimate](ShellAnalysis/Paper2PointBilinear.lean) keeps the condition $dm\le X$ inside the square. The resulting [geometric sum](ShellAnalysis/Paper2KernelGeom.lean) has a separate endpoint for each pair. [Summing over arcs](ShellAnalysis/Paper2Kernel.lean) costs a harmonic sum, including a contribution from coincident phases.
4. [The power calculation](ShellAnalysis/Paper2PointPowers.lean) and [sum over groups](ShellAnalysis/Paper2PointCombine.lean) bound the result on the scale $(X/Q)^\alpha\sqrt Q$. [The limit argument](ShellAnalysis/Paper2PointLimit.lean) uses Lemma 2.4 to convert to the second normalization. There is no additional analytic hypothesis.

[`PointMult`](ShellAnalysis/Paper2PointData.lean) requires multiplicativity on coprime positive arguments. The [tests](TestsPaper2.lean) expand the exponential sum and check the $Q^{-1/6}$ saving at $k=3$ for the constant sequence and [Mathlib’s Möbius function](ShellAnalysis/Paper2PointMobius.lean).

### Theorem 6, §7

[`energy_bound`](ShellAnalysis/Paper2Six.lean) and [`moment_bound`](ShellAnalysis/Paper2Moments.lean) prove both parts of Theorem 6 without additional hypotheses. For fixed $k>2$ they use the same limit on $P$ as Theorem 5. Each estimate holds for every $\epsilon>0$ and all sufficiently large $X$, uniformly in the allowed coefficients. Write $\Psi=|S(X,P)|$.

**Part (i).** For all complex coefficients with $|c_n|\le1$,

$$
\int_0^1 |F_c(t)|^4\,dt\le E_+(S(X,P))\le
\Psi^3 X^{-\min(1/k,(k-2)/(2k))+\epsilon}.
$$

[Orthogonality](ShellAnalysis/Paper2Fourth.lean) gives equality on the left for $c_n=1$. Applying part (ii) at $p=4$ gives the upper bound. The [lower bound](ShellAnalysis/Paper2FourthLower.lean) counts signed differences and gives $\Psi^4/(2X)$. For $k\ge4$, Lean proves both sides of $\Psi^4 X^{-1-\epsilon}\le E_+(S(X,P))\le\Psi^4 X^{-1+\epsilon}$.

**Part (ii).** For multiplicative coefficients with $|c_n|\le1$ and every fixed real $p\ge2$,

$$
\int_0^1 |F_c(t)|^p\,dt\le
\frac{\Psi^p}{X} X^{\max(0,\,1/k-(p-2)(k-2)/(4k))+\epsilon}.
$$

1. [Rational approximation](ShellAnalysis/Paper2MomentCoverDirichlet.lean) by the pigeonhole principle gives $Q\le3\sqrt X$. The [dyadic cover](ShellAnalysis/Paper2MomentCover.lean) contains at most $X^\delta$ pairs of scales for every fixed $\delta>0$ and sufficiently large $X$.
2. [Integration over translated arcs](ShellAnalysis/Paper2MomentIntegral.lean) handles both endpoints of $[0,1]$. The proof takes a sum of nonnegative functions over the whole cover. At each point one suitable approximation suffices, so there is no measurable selection step.
3. [The moment estimate](ShellAnalysis/Paper2MomentSum.lean) applies Theorem 5 to $p-2$ powers and Theorem 4 to the remaining square. The [exponent calculation](ShellAnalysis/Paper2MomentPowers.lean) absorbs both translates and the number of scales into $X^\epsilon$.

The [tests](TestsPaper2.lean) check the fourth moment of $\{1,2,3\}$, the saving at $k=3$, both sides at $k=4$, and the $p=5/2$ moment of the smooth Möbius sum at $k=3$.

**Scope.** All six numbered main results have Lean statements and proofs. Theorems 1 and 2 and Corollary 3 take Bourgain’s theorem as an explicit argument. The axiom audit checks proof dependencies. It does not discharge that argument or the separate hypotheses in Paper 1.

## What is proved for v0.8

Let $L=\log x$ and $Z=\log L$. [`V08.mertens_of_external`](ShellAnalysis/TheoremTwo08.lean) gives
$$
 \exists C>0,\quad |M(x)|\le\sqrt x\exp(C\sqrt L/Z^{3/2})
 \quad\text{for all sufficiently large real }x.
$$

This is the order statement in Remark 1.1(a). Its four explicit hypotheses are

1. `RiemannHypothesis`, Mathlib's RH for the Riemann zeta function.
2. [`ZetaMajorant`](ShellAnalysis/PaperV05.lean), the explicit-formula inequality of Lemma 2.1 with its specified coefficients. The [coefficient estimate](ShellAnalysis/Coefficient.lean) is proved, including the large-shift case.
3. [`Paper2.Bourgain`](ShellAnalysis/Paper2Bourgain.lean), the sum–product statement used for the critical range.
4. [`V08.MultiplicativeLargeSieve`](ShellAnalysis/TheoremTwo08.lean), the multiplicative large sieve of Lemma 2.3 for integer parameters. [`LargeSieveAt`](ShellAnalysis/PrimitiveSieve08.lean) gives the bound with one constant for every positive integer $F,N$, all finite supports in $[1,N]$ and arbitrary complex coefficients. The sum is over primitive characters with $F\le f<2F$.

[`V08.theorem2`](ShellAnalysis/TheoremTwo08.lean) derives [`V08.Theorem2`](ShellAnalysis/PaperV08.lean) from inputs 3 and 4. This is the normalized integral over $[T,2T]$ for $R<p\le P$, with $\kappa_0=1/10$ and $r=\lfloor(H+E)/\log P\rfloor$. The [order transfer](ShellAnalysis/PaperV08.lean) uses that result with inputs 1 and 2. No tail bound, cover, contour estimate, low-height estimate, endpoint estimate or Dirichlet GRH is an additional input. **The derivation from RH alone remains incomplete in Lean.**

### Appendix A.1 and the two estimates for sums over zeros

[`V08.majorant_of_zero_formulas`](ShellAnalysis/MajorantTransfer08.lean) derives `ZetaMajorant` from RH and two explicit analytic hypotheses. [`V08.mertens_of_zero_formulas`](ShellAnalysis/MajorantTransfer08.lean) combines this with Theorem 2. It has five inputs in total, counting Bourgain and the multiplicative large sieve.

**Open in Lean.** [MajorantZeros08](ShellAnalysis/MajorantZeros08.lean) gives the exact statements of both hypotheses.

- `CompletedComparison` compares the zeta logarithms at $1/2+\alpha+it$ and $5/2+it$ using the logarithms of the ratios of distances to the nontrivial zeros. It includes the uniform error from Stirling’s formula. Lean supplies the nonvanishing and summability premises for this application.
- `WeilEstimate` assumes a uniform explicit formula on the critical line. It includes absolute summability and a bounded combined error for the gamma and pole contributions. Its test class `EvenTest` covers continuous decreasing Fourier profiles on $[0,a]$ that vanish at $a$, have bounded value at zero and have nonnegative inverse transform with a prescribed quadratic tail. This class is broader than the particular kernel in the paper. A proof of an explicit formula for one fixed test would still need uniformity in the test and cutoff.

**Checked steps.** With $a=\log X$, use $w=2\pi\nu$ and write $K_L(w)=K(w/(2\pi))/(2\pi)$ on $[0,a]$. The inverse is $2\int_0^a K_L(w)\cos(zw)\,dw$.

1. [MajorantKernel08](ShellAnalysis/MajorantKernel08.lean) defines $K_L$. [MajorantShape08](ShellAnalysis/MajorantShape08.lean) proves continuity, monotonicity, nonnegativity and the zero endpoint. [MajorantOrigin08](ShellAnalysis/MajorantOrigin08.lean) evaluates $K_L(0)$ exactly and proves $K_L(0)\le24$.
2. [MajorantCosine08](ShellAnalysis/MajorantCosine08.lean) evaluates the inner cosine integral. [MajorantInverse08](ShellAnalysis/MajorantInverse08.lean) swaps the two integrals by Fubini. [MajorantReal08](ShellAnalysis/MajorantReal08.lean) proves the pointwise lower bound $\log((4+z^2)/(\alpha^2+z^2))$ and the absolute upper bound $208/z^2$ for $|z|\ge1$.
3. [MajorantSeries08](ShellAnalysis/MajorantSeries08.lean) justifies the geometric expansion by dominated convergence. [MajorantPrimes08](ShellAnalysis/MajorantPrimes08.lean) proves the exact signed difference at displacements $\alpha$ and $2$, including every eligible prime power. [MajorantEndpoint08](ShellAnalysis/MajorantEndpoint08.lean) retains enough exponential decay to bound the endpoint polynomial by $4\sum_{n\ge1}n^{-2}$. [MajorantAnchor08](ShellAnalysis/MajorantAnchor08.lean) bounds $-\log|\zeta(\sigma+it)|$ on each fixed line $\sigma>1$ by absolute convergence of the Möbius series.
4. [MajorantZeros08](ShellAnalysis/MajorantZeros08.lean) uses Mathlib’s RH to put each nontrivial zero on the line, with multiplicity given by `analyticOrderNatAt`. The comparison of sums uses the pointwise lower bound and the summability supplied by `WeilEstimate`. [MajorantTransfer08](ShellAnalysis/MajorantTransfer08.lean) checks the cancellation of the conductor terms and supplies the complete `Lemma21` statement, including the [coefficient bound](ShellAnalysis/Coefficient.lean).

The [tests](Tests.lean) check the cutoff frequency, an interior frequency with $\alpha a\ge1$, the real origin, the signed prime-power inequality and the resulting order of the Mertens bound. The sharp coefficient also uses the two hypotheses described below for §§6–7.

### How the order follows

- [Top07](ShellAnalysis/Top07.lean) and [LongCover07](ShellAnalysis/LongCover07.lean) split each upper strip into 50 pieces of equal logarithmic width. A piece that can reach its threshold satisfies the cutoff bounds of Theorem 2. [Budget07](ShellAnalysis/Budget07.lean) handles the floor in the moment and its cost. The lower strip and the levels with $\xi=mJ^2/H<1$ use the proved ordinary moment.
- [PaperV07](ShellAnalysis/PaperV07.lean) proves a tail bound with the gain $\min(\log J,c\,mJ^2/H)$ in the rate per unit $m$, where $J=\log H$ and $H=\log T$. This capped gain suffices because $mJ^2/H\le 2J$. [Tail07](ShellAnalysis/Tail07.lean) sums the bins, including the first and last levels. This is a variant of §§5 and 8.1 for the order alone.
- The [contour proof](ShellAnalysis/Contour.lean) now reaches $\tau=1/2$. [PaperV08](ShellAnalysis/PaperV08.lean) absorbs the constant prefactor into the exponential. The definition of $M$ uses Mathlib's Möbius function. The old endpoint, low-height and dyadic-integration proofs are reused.

### Paper 1, Theorem 2 and the weighted pairs in §4.1

**Proved without extra hypotheses.** [`V08.theorem2_small_excess`](ShellAnalysis/BandIntegral08.lean) gives the normalized integral bound $r!(C/J)^r$ for all sufficiently large $T$ with $H=\log T$, $J=\log H$, $k=J/\log P$, $1/J\le k\le3/5$ and $0\le E\le H/\log P$. The constant and the threshold are uniform in the real cutoffs $P^{1-4/J}\le R<P$, the excess $E$ and the complex coefficients of modulus at most one. The order is exactly $r=\lfloor(H+E)/\log P\rfloor$.

[`real_band_reduction`](ShellAnalysis/BandIntegral08.lean) works for **all** $E\ge0$. Let $S$ be the set of distinct products of $r$ primes in $(R,P]$, with repetitions allowed. Let $a_r(n)$ count ordered representations and $w=\sum_{R<p\le P}1/p$. Define
$$
 W(D)=\sum_{n\in S}\frac{a_r(n)}n\,\#\{m\in S:0<|n-m|\le D\}.
$$
The normalized moment is at most $A\,r!\,(w^r+W(e^E))$ for an absolute $A$.

1. [BandExpand08](ShellAnalysis/BandExpand08.lean) expands the exact prime sum. [FourierSum08](ShellAnalysis/FourierSum08.lean) applies the majorizing measure to the grouped coefficients. The frequency condition implies $|n-m|\le e^E$ by [BandWindow08](ShellAnalysis/BandWindow08.lean).
2. [BandWeight08](ShellAnalysis/BandWeight08.lean) uses $1/\sqrt{nm}\le(1/n+1/m)/2$. Summing the two orientations gives equal contributions. This yields the weight $1/n$ after summation. [BandOrder08](ShellAnalysis/BandOrder08.lean) bounds the second multiplicity by $r!$ using unique factorization. [Nearby08](ShellAnalysis/Nearby08.lean) separates the diagonal.
3. [BandPairs08](ShellAnalysis/BandPairs08.lean) gives the exact ordered-tuple expression for $W$ and the unconditional estimate $W(D)\le 2D w^r$. For $E\le H/\log P$, [BandRange08](ShellAnalysis/BandRange08.lean) proves $E\le r+1$ and absorbs the number of neighbours into the constant raised to $r$.

[`NearbyBound` and `theorem2_of_nearby`](ShellAnalysis/BandIntegral08.lean) isolate the sufficient estimate $W(e^E)\le(C/J)^r$ on $0\le E\le\delta kH$ with a fixed $\delta>0$ and prove the implication to `V08.Theorem2`.

### Paper 1, common factors and the critical range

**Proved assuming Bourgain.** [`V08.theorem2_critical`](ShellAnalysis/CriticalIntegral08.lean) gives the original integral bound with the full excess allowance on the closed interval $2/5\le k\le3/5$. The constants and height threshold precede the choices of $P,R,E$ and the coefficients. No extra character estimate, RH or GRH is an input.

1. [SplitProduct08](ShellAnalysis/SplitProduct08.lean) recovers the band and length of each factor of a product. [SplitGap08](ShellAnalysis/SplitGap08.lean) divides $n,m$ by their gcd $g$, giving coprime $b,y$ of equal length $r-c$. Since $g|b-y|=|n-m|$ with $b\ne y$, both $g$ and $|b-y|$ are at most $e^E$. Consequently $c(\log P)(1-4/J)\le E$.
2. [SplitOrder08](ShellAnalysis/SplitOrder08.lean) bounds $a_r(gb)$ by $\binom rc a_c(g)a_{r-c}(b)$, allowing repeated primes in $g$ or $b$. [CancelWeight08](ShellAnalysis/CancelWeight08.lean) sums these weights over a cover. The reduced second product is still counted as a distinct integer.
3. [CoprimePairs08](ShellAnalysis/CoprimePairs08.lean) uses both signs of $t=b-y$ and any family covering each $y$ by a divisor $d$. The residue $b\bmod d$ is a unit. [ResidueMoment08](ShellAnalysis/ResidueMoment08.lean) proves the exact character identity and its upper bound, and [ReducedMoment08](ShellAnalysis/ReducedMoment08.lean) sums over $d,t$.
4. [NearbyCharacters08](ShellAnalysis/NearbyCharacters08.lean) bounds $W(e^E)$ by twice the §4.1 cancellation sum without its exterior factorial. The §4.2 modulus length fits inside $r-c$ by `critical_orders`. The [estimate from Paper 2](ShellAnalysis/Paper2.lean) therefore gives $W(e^E)\le 2(101/J)^r$, which [CriticalIntegral08](ShellAnalysis/CriticalIntegral08.lean) absorbs along with the diagonal.

### Paper 1, the lower range and the complete moment estimate

[`V08.lower_nearby`](ShellAnalysis/TheoremTwo08.lean) proves [`LowerNearby`](ShellAnalysis/CriticalIntegral08.lean) from the multiplicative large sieve. For $1/J\le k<2/5$, it allows $0\le E\le kH/100$. This is a variant of §4.3 with a fixed number of prime factors.

1. Put $a=\log P$ and $\ell=\lfloor H/(8a)\rfloor$. [LowerScale08](ShellAnalysis/LowerScale08.lean) derives the needed size conditions, including $J\ge10^6$ and $J^4\le H$, for all sufficiently large $T$. Every eligible product after cancellation has $u=r-c>H/(2a)$ factors. Taking the first $\ell$ gives a divisor $d$ with $H/16\le\log d\le H/8$. The [coverage proof](ShellAnalysis/LowerMoment08.lean) counts the distinct moduli even when primes repeat.
2. For each $F\le f<2F$, [ConductorMass08](ShellAnalysis/ConductorMass08.lean) bounds the sum of $1/\varphi(d)$ over these moduli divisible by $f$ by $e^{-kH/80}F^{-9/10}$. The proof uses $\kappa=k/4$, the [totient bound](ShellAnalysis/ConductorTotient08.lean) and the [Rankin estimate](ShellAnalysis/ConductorRankin08.lean) for the distinct quotients $d/f$.
3. [ConductorCover08](ShellAnalysis/ConductorCover08.lean) regroups the characters by primitive conductor, including $f=1$. [PrimitiveSieve08](ShellAnalysis/PrimitiveSieve08.lean) applies the sieve with $N=F^2$ and $v=\lfloor 2\log F/a\rfloor$, including $v=0$. [SieveExponent08](ShellAnalysis/SieveExponent08.lean) and [LowerBlock08](ShellAnalysis/LowerBlock08.lean) bound the primitive moment and the error from inducing the characters. The factor $F^{9/10}$ cancels the weight $F^{-9/10}$.
4. [ConductorDyadic08](ShellAnalysis/ConductorDyadic08.lean) sums at most $H$ blocks. The saving absorbs $H e^{a+E}$. [LowerSum08](ShellAnalysis/LowerSum08.lean) sums over $c$ by the binomial theorem and [LowerMoment08](ShellAnalysis/LowerMoment08.lean) concludes the bound for $W(e^E)$.

[`V08.theorem2`](ShellAnalysis/TheoremTwo08.lean) takes the smaller of the two positive allowances. The same $\delta,C>0$ work for $1/J\le k\le3/5$, $0\le E\le\delta kH$, uniformly in $P,R,E$ and the coefficients. The [tests](Tests.lean) state this with the coefficient bound restricted to the primes in the band. They also check $W(2)=7/12$ for the products $4,6,9$, the two orientations of a reduced pair, repeated factors, and the quotients $12/6,18/6$.

### Independent parts of the arithmetic proof

[`V08.proposition31` and `V08.uniform_critical`](ShellAnalysis/Proposition08.lean) take one proposition `V08.SmoothInput`. For $\log P/\log\log X\in[3/2,3]$ it asks for an energy bound $E_+(A)\le\Psi(X,P)^3 X^{-\rho}$ on every set of smooth integers up to $X$ and the upper bound $\Psi(X,P)\le X^{1-\log\log X/\log P+\epsilon/6}$, uniformly for sufficiently large $X$. Here $\rho>0$ is fixed before $\epsilon>0$. [Smooth08](ShellAnalysis/Smooth08.lean) defines $\Psi$ by counting actual integers. The [Paper 2 application](ShellAnalysis/Paper2.lean) derives this entire input from `Paper2.Bourgain` via `Paper2.product_estimate`.

- [Growth08](ShellAnalysis/Growth08.lean) proves the threshold can be chosen before the band. [EnergyBands07](ShellAnalysis/EnergyBands07.lean) expands the complex Dirichlet character sum, including the principal characters, over all ordered tuples. [Energy07](ShellAnalysis/Energy07.lean) proves the orthogonality and collision estimates. The proof takes $\theta=\min(\rho/2,1/4)$ and saves $X^{-\theta/5}$ throughout $2v\le u\le6v$.
- [EnergyTransfer08](ShellAnalysis/EnergyTransfer08.lean) supplies the remaining estimates from [prime mass](ShellAnalysis/Mass08.lean), [Rankin's bound](ShellAnalysis/Rankin08.lean), [ordered multiplicities](ShellAnalysis/Multiplicity08.lean), [pointwise divisibility](ShellAnalysis/Incidence08.lean) and [total incidence](ShellAnalysis/Total08.lean). The weaker multiplicity $v^v$ is sufficient because $vJ\le H$.
- [Critical08](ShellAnalysis/Critical08.lean) pays $e^E$ and sums over cancelled factors in the character expression of §4.2. [Conductors07](ShellAnalysis/Conductors07.lean) supplies the order bounds and induced-character comparison in §4.3, including the maximum before summation.

### The leading coefficient and Appendix B

[Dispersion07](ShellAnalysis/Dispersion07.lean) verifies the seven inequalities in Lemma 6.2 for $1/2\le\theta<66/107$, the endpoint algebra, the compact optimization and the earlier exponential profile. [Gamma08](ShellAnalysis/Gamma08.lean) proves the convolution identity and the actual integrals $A=389/128$ and $\mathcal V_G=407/2916$ for §8.3. [Coefficient08](ShellAnalysis/Coefficient08.lean) and [Bounds08](ShellAnalysis/Bounds08.lean) prove the scalar optimum and the interval $3.72945314<C_*<3.72945315$ by real inequalities, including exponential remainder bounds.

### Paper 1, §6.1. Conductors and the residue count

[`residue_of_pascadi`](ShellAnalysis/PasTransfer08.lean) derives [`ResidueEstimate`](ShellAnalysis/JointResidues08.lean) from the multiplicative large sieve and [`Pascadi`](ShellAnalysis/PasInput08.lean). Only the upper range uses the latter. Lean proves the fixed-margin bound needed in §6.2.

Write $H=\log T$, $J=\log H$, $U=\log m$, $\xi=mJ^2/H$, $P=\exp(H/m)$. For fixed $K,C>0$, $0<l\le\xi\le u$ and $0<\eta<66/107$, the bound uses some $\eta<\sigma<\theta<66/107$. Set $Q=\exp(\theta H)$. For each signed shift $0<|t|\le\exp(\eta mJ)$ and $|k-m|\le Cm/J$, the conclusion is
$$
 \sum_{d\in\mathcal D}\ \sum_{\substack{p_1,\ldots,p_k\in\mathcal P\\ b=p_1\cdots p_k\equiv t\bmod d\\ (b,d)=1}}\frac1b
 \le J^{-k}\exp(-\sigma mJ).
$$
Here $\mathcal P$ consists of the primes in $[P^{1-K/U},P]$ and $\mathcal D$ of the integers in $(Q/P,Q]$ with prime factors in $\mathcal P$. The tuples are ordered. On the congruence, $(b,d)=1$ is equivalent to $(t,d)=1$. This fixed margin suffices because $\xi H/J=mJ\ge lH/J$, so the paper's uniform $o(H/J)$ can be absorbed by $(\theta-\sigma)mJ$.

**The conductor split.** [ShiftSplit08](ShellAnalysis/ShiftSplit08.lean) separates characters of conductor at most $T^\tau$ for a fixed $0<\tau<1/2$. For a unit shift the remaining kernel is the congruence indicator at $b/t$ minus the small-character sum at $b/t$ divided by $\varphi(d)$. Both terms vanish on nonunit shifts. [ShiftCover08](ShellAnalysis/ShiftCover08.lean) covers the small conductors by dyadic blocks, including the principal character and the last partially used block.

**The small conductors.** [`shift_small`](ShellAnalysis/ShiftSmall08.lean) bounds their contribution by half of the displayed budget for any fixed $\sigma<\theta\le1$. The following choices differ slightly from the paper.

- [ShiftScale08](ShellAnalysis/ShiftScale08.lean) takes $a=H/m$ and $\kappa a=J-3\log J$, so $a\le e^{\kappa a}=H/J^3\le m$ eventually. This lets the proof use the unnormalized weights $1/p$ and the constant mass bound $\sum_{p\in\mathcal P}1/p\le5$.
- [ShiftRankin08](ShellAnalysis/ShiftRankin08.lean), [ShiftEuler08](ShellAnalysis/ShiftEuler08.lean) and [ShiftWeight08](ShellAnalysis/ShiftWeight08.lean) bound the sum of $1/\varphi(d)$ over $d$ divisible by $f$ by $\exp(a-\kappa\theta H+50e^{\kappa a}) f^{\kappa-1}$. Each complementary factor $d/f$ occurs once.
- Choose $0<r\le1/10$ with $2(1+5r)\tau\le1-r$. For a block $F\le f<2F$, [ShiftExponent08](ShellAnalysis/ShiftExponent08.lean) and [ShiftBlock08](ShellAnalysis/ShiftBlock08.lean) use $v=\lfloor(1+5r)\log F/a\rfloor$. Then $2v\le k$, $P^v\le F^2$ and the large sieve and change of level cost at most a factor $F^{1-r}$ in the conductor variable. This cancels against $f^{\kappa-1}$ since $\kappa\le r$ eventually.
- [ShiftBudget08](ShellAnalysis/ShiftBudget08.lean) pays for the blocks, floors, normalization $J^k$ and the two halves of the budget using the fixed gap $\theta-\sigma$.

**Below $1/2$.** Take $\tau=\theta<1/2$. [ShiftFull08](ShellAnalysis/ShiftFull08.lean) uses the fact that the conductor divides the modulus. [`shift_below_half`](ShellAnalysis/ShiftResidue08.lean) gives the bound for all integer shifts from the multiplicative large sieve alone.

**Large conductors for $1/2\le\eta<66/107$.** [`discrepancy_of_pascadi`](ShellAnalysis/PasDiscrepancy08.lean) derives [`ShiftDiscrepancy`](ShellAnalysis/ShiftResidue08.lean) from `Pascadi`. This means that for fixed parameters one can choose $\eta<\theta<66/107$, $0<\tau<1/2$ and $\delta>0$ with
$$
 \sum_{d\in\mathcal D}\left|\sum_b \gamma_k(b)\,\mathcal E_{T^\tau}(b/t;d)\right|\le T^{-\delta}.
$$
Here $\gamma_k(b)$ counts ordered tuples of product $b$ divided by $b$, and the kernel is extended by zero at nonunit shifts. The absolute value is taken after summing over $b$. [`shift_power`](ShellAnalysis/ShiftResidue08.lean) proves that any such power saving supplies the second half of the budget.

#### External input and its use in §6.1

[`V08.Pascadi`](ShellAnalysis/PasInput08.lean) is a restricted consequence of [Alexandru Pascadi, *Smooth numbers in arithmetic progressions to large moduli*, Compositio Math. 161 (2025), Theorem 4.2](https://doi.org/10.1112/S0010437X2500747X). Paper 1 states it in Lemma 2.6. The definition is an explicit hypothesis. The following comparison uses the published §3 notation, kernel following (4.1) and formulas (4.2)–(4.3).

| Published statement | Specialization in Lean |
|---|---|
| Parameters and uniformity | After choosing sufficiently small $e>0$, the saving exponent $\delta>0$ and the implied constant $W>0$ precede all lengths, shifts, cutoffs and sequences. |
| Shift and scale | $a_1=t\ne0$, $a_2=1$, $x=MNP$ with $P$ denoting the third length. All five lengths exceed 2. The explicit size constraint is $\lvert t\rvert\le x^\delta$. |
| Seven size inequalities | [`V07.PascadiBox`](ShellAnalysis/Dispersion07.lean) uses strict inequalities with constant one in the order of (4.2). Lean requires them for **every** $v\in[0,7/32]$, hence also at the spectral parameter in the published theorem. The spectral bound is included in this external specialization. |
| Dyadic intervals and support | [PasData08](ShellAnalysis/PasData08.lean) uses $(M,2M]$ and likewise for the other variables. For finite subsets, extend each coefficient by zero. The same three sequences are used at every modulus. Dropping moduli is valid because the outer summands are norms. |
| Conductor cutoff and kernel | The cutoff is $D=\exp L$ with $1\le D\le x^e$. [`shiftKernel_primitive`](ShellAnalysis/PasKernel08.lean) checks the primitive character expansion, including its unit indicator. [`shiftKernel_nonunit`](ShellAnalysis/ShiftSplit08.lean) gives zero for moduli sharing a factor with the shift. |
| Estimate | The norm encloses the whole triple sum at each modulus. The bound is $Wx(\log x)^4/\min(x^\delta,\sqrt D)$ as in (4.3). |

**Checked application.** [PasSplit08](ShellAnalysis/PasSplit08.lean) partitions the ordered tuple into three consecutive groups. For $\mu=1-\theta-10e$ and $\lambda=2\theta-1+20e$, [PasRanges08](ShellAnalysis/PasRanges08.lean) takes $i=\lfloor\mu m\rfloor$ twice, then $k-2i$ positions. This differs from the paper’s rounding relative to $k$. The proof absorbs the full $|k-m|$ error in the third group and checks the actual product ranges.

[PasCount08](ShellAnalysis/PasCount08.lean) bounds each bin count by $10H$. [PasBins08](ShellAnalysis/PasBins08.lean) sums over the four indices. [PasGeometry08](ShellAnalysis/PasGeometry08.lean) verifies the seven conditions with perturbed logarithmic endpoints and $H/2\le\log x\le2H$. The cutoff is $T^{e/2}$. [PasCoefficients08](ShellAnalysis/PasCoefficients08.lean) normalizes the sequences on each bin and bounds the cost by $k! / x$.

[PasBoxes08](ShellAnalysis/PasBoxes08.lean) applies the same external estimate to every box. With $g=\min(\delta/2,e/4)$ it obtains at most $(10H)^4 k! W(2H)^4\exp(-gH)$. [PasCost08](ShellAnalysis/PasCost08.lean) checks the shift size and reduces the last expression to $T^{-g/2}$. The saving exponent in `ShiftDiscrepancy` is therefore $g/2$.

### Paper 1, §6.2. From a residue count to mixed moments

[`mixed_moments_of_pascadi`](ShellAnalysis/PasTransfer08.lean) derives [`MixedMoments`](ShellAnalysis/EdgeBands08.lean) from the multiplicative large sieve and `Pascadi` via [the residue estimate](ShellAnalysis/JointMixed08.lean). For $0<\eta<1/2$, [`mixed_moments_below_half`](ShellAnalysis/ShiftTransfer08.lean) needs only the multiplicative large sieve as an external result.

**Conclusion.** `MixedMoments` is the uniform form of §6.2 used here. For a fixed partition of $[0,K)$, let $w_i$ be the left endpoints and $P_i(t)$ the actual prime sums over the half-open bands. For a fixed order allowance $C>0$ and error $\rho>0$, sufficiently accurate band variances give
$$
 \frac{1}{T}\int_T^{2T}\prod_i |P_i(t)|^{2r_i}\,dt
 \le e^{\rho m}\prod_i r_i!\left(\frac{D_i}{U}\right)^{r_i}.
$$
Here $H=\log T$, $J=\log H$, $U=\log m$ and $\xi=mJ^2/H$. [`AdmissibleOrders`](ShellAnalysis/EdgeOrders08.lean) requires $|\sum_i r_i-m|\le Cm/J$ and $\sum_i r_i(H/m)(1-w_i/U)\le H+\eta\xi H/J$. The variance tolerance is chosen before the block, level and coefficients. At $\eta=0$, [`mixed_moments_zero`](ShellAnalysis/JointMixed08.lean) proves the same bound with no residue estimate.

- [JointExpand08](ShellAnalysis/JointExpand08.lean) expands the prime polynomials. [JointCount08](ShellAnalysis/JointCount08.lean) uses unique factorization to bound the multiplicity of each product by $\prod_i r_i!$.
- [JointLength08](ShellAnalysis/JointLength08.lean) proves the length bound. Up to $T$, [JointShort08](ShellAnalysis/JointShort08.lean) eliminates unequal products by Fourier support. For longer products [JointDiagonal08](ShellAnalysis/JointDiagonal08.lean) pairs the two orientations using $2|a_N a_M|\le |a_N|^2+|a_M|^2$. Cauchy–Schwarz within each product keeps $\prod_i r_i!$ even for unequal pairs. [JointWindow08](ShellAnalysis/JointWindow08.lean) then drops the band restrictions via [JointFlatten08](ShellAnalysis/JointFlatten08.lean).
- [JointCancel08](ShellAnalysis/JointCancel08.lean) cancels common factors, with both signs of the difference. [JointRange08](ShellAnalysis/JointRange08.lean) checks the reduced order window with $C+2u$ in place of $C$. [JointDivisor08](ShellAnalysis/JointDivisor08.lean) selects a divisor of the second reduced product in $(Q/P,Q]$.
- [JointNearby08](ShellAnalysis/JointNearby08.lean) applies the residue bound for each shift. [JointAbsorb08](ShellAnalysis/JointAbsorb08.lean) uses $\sigma>\eta$ to cover the shifts and counting losses. [JointVariance08](ShellAnalysis/JointVariance08.lean) absorbs the remaining constants and variance errors uniformly over the orders.

### Paper 1, §6.3. From joint moments to the sharp probability bound

[`profile_tail_of_external`](ShellAnalysis/ShortTransfer08.lean) derives [`ProfileTail`](ShellAnalysis/SharpTail08.lean) for the §8.3 profile. [`profile_tail_of_bands`](ShellAnalysis/EdgeTransfer08.lean) combines the mixed moments with [`BandConstruction`](ShellAnalysis/EdgeMajorant08.lean). Lean [builds those bands](ShellAnalysis/ShortTransfer08.lean) from RH and the two zero estimates, using the proved taper, variance and short-strip bounds. The [grid](ShellAnalysis/TaperGrid08.lean) and the bound $50(1+K)$ are fixed before the tolerance for the variance.

**What the deduction checks**

- [EdgeShort08](ShellAnalysis/EdgeShort08.lean) uses the proved short moment. [EdgeAway08](ShellAnalysis/EdgeAway08.lean) pays for the union of the short bands. [EdgeMesh08](ShellAnalysis/EdgeMesh08.lean) covers the remaining large values with a fixed finite grid of rounded thresholds.
- [EdgeVariance08](ShellAnalysis/EdgeVariance08.lean) proves positivity of $D_i=4\int_{I_i}G(w)^2\,dw$ and $\sum_i e^{-w_i}D_i\le e^\rho\mathcal V_G$ when all widths are at most $\rho$. It uses the integral defining $\mathcal V_G$, whose value is $407/2916$. [EdgeWeights08](ShellAnalysis/EdgeWeights08.lean) applies Cauchy–Schwarz and constructs the weights.
- [EdgeScale08](ShellAnalysis/EdgeScale08.lean) and [EdgeOrders08](ShellAnalysis/EdgeOrders08.lean) choose integer orders and prove both order restrictions. [EdgeFactorial08](ShellAnalysis/EdgeFactorial08.lean) uses an elementary logarithmic inequality in place of Stirling's formula. [EdgeProduct08](ShellAnalysis/EdgeProduct08.lean) proves the product Markov bound, including zero thresholds.
- [EdgeJoint08](ShellAnalysis/EdgeJoint08.lean) bounds one profile with rate loss $8\rho$. [EdgeLoss08](ShellAnalysis/EdgeLoss08.lean) and [EdgeUnion08](ShellAnalysis/EdgeUnion08.lean) include the finite union at a total loss of $9\rho$. Taking $\rho=\min(\epsilon/9,1/2)$ gives the required tolerance. The deduction specializes to the §8.3 profile with $0<b\le1$ and $0<\eta<66/107$. The paper's general assertion for every admissible profile is outside this check.

### Paper 1, §7, §8.3 and Appendix A.2. The gamma taper

The formal proof uses a variant of the multiplier. With $s=\alpha a$ it takes $\lambda=\max(0,\log(1/s)-2)$. The paper uses an integral. The [pointwise lower bound](ShellAnalysis/TaperExPoint08.lean) and its [integral](ShellAnalysis/TaperExcess08.lean) justify this choice directly. The result covers the gamma profile used for the sharp coefficient. It does not establish every displayed estimate for the other tapers in §7.

- [TaperCovariance08](ShellAnalysis/TaperCovariance08.lean) compares the cosine transforms near zero. [TaperInverse08](ShellAnalysis/TaperInverse08.lean) proves the inverse formula and [TaperTail08](ShellAnalysis/TaperTail08.lean) controls the tail. [TaperTests08](ShellAnalysis/TaperTests08.lean) verifies the two test functions separately.
- [TaperZeros08](ShellAnalysis/TaperZeros08.lean) sums the majorization over zeros. [TaperFormula08](ShellAnalysis/TaperFormula08.lean) uses RH, `CompletedComparison` and both sides of `WeilEstimate`. The subtracted flat test needs the lower inequality. [TaperPrimes08](ShellAnalysis/TaperPrimes08.lean) gives the signed correction $-2\lambda y(C_\psi(y)-(1-y))/\ell$ at $p^\ell$.
- [TaperGamma08](ShellAnalysis/TaperGamma08.lean) normalizes the §8.3 profile. For $U=\log m\ge10$ and $0\le2w\le U$, [TaperEdge08](ShellAnalysis/TaperEdge08.lean) proves $|U C_\psi(1-w/U)-G(w)|\le40w/U$. [TaperOrigin08](ShellAnalysis/TaperOrigin08.lean) and [TaperCost08](ShellAnalysis/TaperCost08.lean) give the upper cost $389/128$ with arbitrarily small slack.
- [TaperBudget08](ShellAnalysis/TaperBudget08.lean) absorbs higher powers and the uniform constant. [TaperLevel08](ShellAnalysis/TaperLevel08.lean) gives the resulting bound on $W$ with the explicit prime coefficients `gammaPrime`. [TaperLinear08](ShellAnalysis/TaperLinear08.lean) bounds these by $50(1+w_p)$, where $w_p=U(1-\log p/a)$ and $a=H/m$. [TaperPartition08](ShellAnalysis/TaperPartition08.lean) proves that equality at $w_p=K$ belongs to the short strip.

### Paper 1, §6. Variance for the gamma coefficients

[`gamma_prime_variance`](ShellAnalysis/PrimeVariance08.lean) proves [`GammaPrimeVariance`](ShellAnalysis/TaperInputs08.lean) without any analytic assumptions. For fixed $0\le r<s$, uniformly on the compact parameter rectangles in the statement, the result is
$$
 U\sum_{r\le w_p<s}\frac{|\beta_p|^2}{p}\longrightarrow 4\int_r^s G(w)^2\,dw.
$$
Here $U=\log m$, $a=H/m$, $y=\log p/a$, $w_p=U(1-y)$ and $\beta_p$ is the signed coefficient `gammaPrime`.

- [PrimePsi08](ShellAnalysis/PrimePsi08.lean) proves $\sum_{p\le e^v}(\log p)/p=v+O(1)$ for $v\ge1$ from factorial valuations, Chebyshev’s bound and a summable remainder. [PrimeIntervals08](ShellAnalysis/PrimeIntervals08.lean) subtracts two such estimates. The resulting weights $(U/a)(\log p)/p$ have total mass $s-r+O(U/a)$ on the band. [PrimeWindow08](ShellAnalysis/PrimeWindow08.lean) proves the uniform scale estimates, including $U/a\to0$.
- [PrimeSigned08](ShellAnalysis/PrimeSigned08.lean) keeps the sign of the series. [PrimeCoeffTerm08](ShellAnalysis/PrimeCoeffTerm08.lean) and [PrimeCoeffSeries08](ShellAnalysis/PrimeCoeffSeries08.lean) give an error at most $10(1-y)$ for the leading term $2y(1-y)\log(1/(\alpha a))$ of the positive series. [PrimeScalar08](ShellAnalysis/PrimeScalar08.lean) and [PrimeProfile08](ShellAnalysis/PrimeProfile08.lean) combine the negative series with the taper correction before squaring. The comparison is $|\beta_p|^2=4yG(w_p)^2+o(1)$ uniformly on the band. The factor $y$ is already present in the reference weights.
- [PrimeIntegral08](ShellAnalysis/PrimeIntegral08.lean) passes from interval masses to the integral by uniform continuity. [PrimePerturb08](ShellAnalysis/PrimePerturb08.lean) controls the uniform error. The [regression tests](Tests.lean) instantiate the band $[0,1)$ and the two sharp conclusions without a variance hypothesis.

### Short prime sums

[`gamma_short_budget`](ShellAnalysis/ShortBudget08.lean) proves [`GammaShortBudget`](ShellAnalysis/TaperInputs08.lean) in full, with no extra analytic assumption. The proof uses a variant of §6.3. The paper splits off the primes with $\log p\le a/4$ and uses separate orders. Lean uses a single order rule, with the final boundary near $a/2$.

- [ShortGrid08](ShellAnalysis/ShortGrid08.lean) chooses $K\ge1$ before the height. For $k=0,\dots,\lfloor U/2-K\rfloor$, set $j=K+k$, $b_k=a(1-j/U)$ and $r_k=\lfloor m(1+j/U)\rfloor$. The next boundary after the last index is zero. Each strip includes its upper endpoint. Since $ma=H$, one has $r_k b_k\le H(1-(j/U)^2)\le H$. This bounds every product by $T$, including tuples with repetitions.
- [ShortMass08](ShellAnalysis/ShortMass08.lean) gives $\sum |\beta_p|^2/p\le C(j+1)^4/U$ on every strip. On a unit band, the first Mertens estimate bounds the prime mass and the coefficient is $O(1+j)$. For the last strip, $j\ge U/4$, so the same envelope covers the global $O(U^3)$ estimate.
- [ShortRate08](ShellAnalysis/ShortRate08.lean) assigns $v_k=\rho m/(4(j+1)^2)$. The sum is at most $\rho m/2$ by telescoping. Since $\log H\le3U$, the required rate plus $m$ is at most $m(U+\log U+D)$ for a fixed $D$.
- [ShortFactor08](ShellAnalysis/ShortFactor08.lean) uses $r_k!\le r_k^{r_k}$ and $r_k U\ge mU+mj/2$. A sufficiently large fixed $K$ absorbs the loss from $(j+1)^8$ and all fixed constants. [ShortJoin08](ShellAnalysis/ShortJoin08.lean) verifies the finite decomposition and all fields of [`ShortRemainder`](ShellAnalysis/EdgeShort08.lean).
- The [tests](Tests.lean) check the last index and both endpoints of the construction. They instantiate Theorem 1, the decimal coefficient and Corollary B.3 directly with the six inputs below.

### Paper 1, §8.1. From probability bounds to the first moment

Let $Y=b\sqrt L\,Z^{3/2}$ for any fixed $b>0$. Write $W(t)=-\log|\zeta(1/2+1/Y+it)|$, $H=\log T$, $J=\log H$, $V=\log J$, $\xi=mJ^2/H$ and $d=Y/(HJ)$.

- [`first_moment_order`](ShellAnalysis/SharpOrder08.lean) gives part (i) from RH, Lemma 2.1 and the long moments supplied by Theorem 2. The [regression](Tests.lean) derives these moments from Bourgain and the multiplicative large sieve, then checks a single constant over the entire range $L^{1/3}\le H\le 2L+1$.
- [`first_moment_of_edge`](ShellAnalysis/SharpFirst08.lean) proves the implication in part (ii) for $A\ge1$, $v>0$ and $\eta>0$ whenever the corresponding [`EdgeTail`](ShellAnalysis/SharpTail08.lean) holds. The proof gives, for every $\delta>0$ and all sufficiently large $x$, uniformly over the same heights,
$$
\log\!\left(\frac1T\int_T^{2T} e^{W(t)}\,dt\right)
\le \left(\frac{2v e^{A-1}}{\eta}+\delta\right)\frac{Y}{Z^3}.
$$

**The probability estimate obtained from these inputs.** [`ProfileTail`](ShellAnalysis/SharpTail08.lean) specializes the following probability bound to $A=389/128$, $v=407/2916$, $0<b\le1$ and $0<\eta<66/107$. Fix $0<l\le u$ and $\epsilon>0$. For all sufficiently large $x$, all the stated heights and all integers $\lceil H^{1/3}\rceil\le m<\lfloor 2H/J\rfloor$ with $\xi,d\in[l,u]$, the required estimate is
$$
\frac{\operatorname{meas}\{t\in[T,2T]: W(t)>m(\log m+\log(Y/H)+2+A)\}}{T}
\le \exp\big(-m[\log m+V+1+\log(4/v)+\eta\xi-\epsilon]\big).
$$
The mass formulation allows an empty exceptional set. The threshold for $x$ can depend on the rectangle and the tolerance. The proof uses a common interval for both coordinates, since any two fixed positive compact intervals fit in one such interval.

**How the summation works**

1. The [lower strip](ShellAnalysis/LowerStrip.lean) now gives $3V$ beyond $\log m$. [`all_levels_two`](ShellAnalysis/LongCover07.lean) and [`coarse_blocks`](ShellAnalysis/SharpCoarse08.lean) give a gain $\min(2V,c\xi)$ beyond $\log m+V$, up to a fixed additive cost. This is a capped variant of §5. It implies the earlier $V$ cap.
2. On the capped branch $\xi\le2J$ makes the normalized cost at most $2e^{D-1}/J$ for a fixed $D$. [SharpCap08](ShellAnalysis/SharpCap08.lean) and [SharpLocalize08](ShellAnalysis/SharpLocalize08.lean) handle the two branches. [SharpOutside08](ShellAnalysis/SharpOutside08.lean) proves that a bin exceeding the coarse allowance must have $Y>H$ and both parameters in one fixed compact interval.
3. Inside that interval, [SharpRatio08](ShellAnalysis/SharpRatio08.lean) proves $H\ge\sqrt L$ eventually, hence $Z^3\le8J^3$. [SharpEdgeCost08](ShellAnalysis/SharpEdgeCost08.lean) keeps the exact factor $8$ and controls the uniform rate error. [SharpLevels08](ShellAnalysis/SharpLevels08.lean) and [SharpSummation08](ShellAnalysis/SharpSummation08.lean) pay for the first level, the step to the next level and the number of bins, then bound the integral.

### Paper 1, §8.2. From the first moment to the sharp coefficient

[`V08.sharp_mertens_of_external`](ShellAnalysis/ShortTransfer08.lean) gives, for every $\epsilon>0$ and all sufficiently large real $x$,
$$
 |M(x)|\le \sqrt{x}\exp\!\left((C_*+\epsilon)\frac{\sqrt L}{Z^{3/2}}\right).
$$
The sharp theorem and Corollary B.3 have exactly six explicit inputs. Their statements are linked here so that a reader can check the scope of the formalization.

| Input | Role |
| --- | --- |
| Mathlib’s `RiemannHypothesis` | Critical-line zeros and the contour argument |
| [`CompletedComparison`](ShellAnalysis/MajorantZeros08.lean) | Uniform comparison of log zeta with a sum over zeros |
| [`WeilEstimate`](ShellAnalysis/MajorantZeros08.lean) | Uniform explicit formula for the test functions |
| [`Paper2.Bourgain`](ShellAnalysis/Paper2Bourgain.lean) | Product-set estimate used in the long moments |
| [`MultiplicativeLargeSieve`](ShellAnalysis/TheoremTwo08.lean) | Character sums and the small conductors |
| [`Pascadi`](ShellAnalysis/PasInput08.lean) | Triple convolution estimate for the large conductors |

These six statements are hypotheses in the development. The Lean proof derives both prime estimates and the resulting tail bound. [`sharp_mertens_decimal`](ShellAnalysis/ShortTransfer08.lean) uses $C_*<3.72945315$ to deduce the eventual bound with that decimal. The proof supplies no numerical threshold for $x$.

[`sharp_moment_of_profile`](ShellAnalysis/SharpProfile08.lean) supplies [`SharpFirstMoment`](ShellAnalysis/SharpMoment08.lean) to the [contour transfer](ShellAnalysis/SharpTransfer08.lean). The order theorem requires no sharp probability estimate.

**The checked transfer.**

1. [SharpShift08](ShellAnalysis/SharpShift08.lean) keeps the displacement $1/Y$ and verifies the identities $L/Y=S/b$ and $Y/Z^3=bS$ in the exponent, with $S=\sqrt L/Z^{3/2}$. [SharpContour08](ShellAnalysis/SharpContour08.lean) uses the existing fixed right line $21/20$ and the local Jensen bound. For $b\le1$ the horizontal intervals lie inside the old intervals. Only the explicit cost in the Jensen bound needs a monotonicity comparison.
2. [SharpMoment08](ShellAnalysis/SharpMoment08.lean) applies the uniform first moment at the actual displacement. [SharpVertical08](ShellAnalysis/SharpVertical08.lean) covers the remaining part of the vertical line by dyadic intervals. [SharpAbsorb08](ShellAnalysis/SharpAbsorb08.lean) absorbs the truncation error, low interval length and number of blocks into an arbitrary positive multiple of $S$ in the exponent.
3. [SharpEndpoint08](ShellAnalysis/SharpEndpoint08.lean) proves that replacing $x$ by $\lfloor x\rfloor+1/2$ preserves the leading coefficient. [SharpPerron08](ShellAnalysis/SharpPerron08.lean) splits the tolerance into thirds and obtains $1/b+\omega b+\epsilon$ for any fixed $0<b\le1$ and $\omega>0$.
4. [SharpChoice08](ShellAnalysis/SharpChoice08.lean) fixes the limiting optimizer $b=2/C_*<1$ and chooses $\eta$ strictly below $66/107$ before applying the eventual first moment. The proof requires no uniformity as $\eta$ approaches the endpoint. The [regressions](Tests.lean) check the first-moment specialization with the numerical profile parameters, the eventual coefficient $3.72945315$ and Corollary B.3. The proof gives no numerical threshold for $x$.

[Shell07](ShellAnalysis/Shell07.lean) proves the dyadic summation-by-parts argument with $\lfloor N/2\rfloor$, the endpoint term and the actual Möbius weights. [`V08.dyadic_of_external`](ShellAnalysis/TheoremTwo08.lean) gives the order under the same four hypotheses as `V08.mertens_of_external`. [`V08.sharp_dyadic_of_external`](ShellAnalysis/ShortTransfer08.lean) gives Corollary B.3 with $2C_*+\epsilon$ from the same six inputs as the sharp bound. The Shell conjecture remains open in this development.

## Earlier v0.5 and v0.5.1 results

The following section numbers refer to [v0.5](../../papers/Paper1_Mertens_Close_Products/versions/CC-Mertens-Close-Products_v0.5.tex). The corresponding proofs are retained for comparison.

[PaperV05.lean](ShellAnalysis/PaperV05.lean) gives two conditional estimates for all sufficiently large real $x$. With $L=\log x$ and $Z=\log L$, the conclusion is

$$
 |M(x)|\le K\sqrt{x}\exp\left(B\frac{\sqrt L}{Z^{\beta}}\right)
$$

for some positive constants $B,K$. The constants and the threshold for $x$ need not be effective.

| Result | Denominator power | Hypotheses in Lean |
|---|---|---|
| `ShellAnalysis.theorem1` | $\beta=1+\tau$ for each fixed $0<\tau<1/4$ | `RiemannHypothesis`, `SmoothedCharacterEstimate`, `ZetaMajorant` |
| `ShellAnalysis.corollary1` | $\beta=1$ | `RiemannHypothesis`, `ZetaMajorant` |

Theorem 1 still requires derivations of the estimates below from RH and Dirichlet GRH. Corollary 1 requires only the first of those derivations. No moment bound, polynomial cover, low-height bound or shifted contour estimate is an assumption in these statements. Theorem 2 and the large sieve of §3.5 are outside the formalization.

### Analytic inputs still to prove

1. **Lemma 2.1 under RH.** [`ZetaMajorant`](ShellAnalysis/PaperV05.lean) is the explicit-formula inequality for $-\log|\zeta(1/2+\alpha+it)|$ with the coefficients of [MajorantData](ShellAnalysis/MajorantData.lean). The shift factor $n^{-\alpha}$ is included in the coefficients. The inequality is uniform for sufficiently large $t$, $0<\alpha\le1$, $2\pi\le a=\log X\le(\log t)^{2/3}$ and $\log(1/\alpha)\le10a$. The proof does not assume the coefficient asymptotic.
2. **Lemma 2.4 under Dirichlet GRH.** [`SmoothedCharacterEstimate`](ShellAnalysis/PrimeEstimates.lean) asks for one fixed smooth nonnegative weight on $[1/4,2]$, at least one on $[1/2,1]$, and a bound $D\sqrt P\log(2d)/\log P$ on the weighted prime sum for every integer $P\ge8$ and every nonprincipal character modulo $d$. The same weight and constant work for all such $P,d$.

### Earlier proof map

- **Coefficient estimate (2.1).** [`coefficient_bound`](ShellAnalysis/Coefficient.lean) proves the estimate with constant 5 for all positive shifts and cutoffs. For $\alpha a\ge1$, [`coefficient_large_shift`](ShellAnalysis/Coefficient.lean) gives $5/b$ at $n=p^b$. The proof uses a logarithmic series and a geometric series. This supplies the coefficient component of the earlier `Lemma21` hypothesis.
- **§3.4.** [`uniform_band`](ShellAnalysis/UniformBand.lean) constructs the [`Band`](ShellAnalysis/PrimeMoment.lean) data. [`uniform_prime_moment`](ShellAnalysis/Prop31.lean) gives the normalized integral of Proposition 3.1 in all three ranges for integer $P$, $T=e^H$. It takes Lemma 2.4 in **every** range. The moment constant precedes the choice of $s$. The lower threshold for $H$ may depend on $s$.
- **§4.1.** [`eventually_prime_reduction`](ShellAnalysis/Majorant.lean) handles the terminal level and bounds higher prime powers at every lower level, including the case $\alpha\log X\ge1$. The resulting coefficient sequence is fixed across the entire height interval at each level.
- **§§4.2–4.4.** [`level_covers` and `uniform_covers`](ShellAnalysis/LevelCover.lean) construct the polynomials and verify their combined costs, uniformly in the height and level. [`raw_of_cover`](ShellAnalysis/Pieces.lean) then proves the two rates of (4.1) using actual integrals, Markov's inequality and a finite union. [`mertens_of_pieces`](ShellAnalysis/Pieces.lean) completes the transfer.

- **Corollary 1.** [`ordinary_levels`](ShellAnalysis/OrdinaryEndpoint.lean) proves the first rate of (4.1) at every level using the short moment, which suffices because the two rates coincide at $\tau=0$. It uses $Y=\sqrt L Z$ directly and does not take a limit in Theorem 1. This route requires no character estimate.
- **§6.** [`low_height_of_rh` and `shifted_contour`](ShellAnalysis/Contour.lean) prove both former contour inputs. The low-height bound follows from RH. The shift uses RH and Lemma 2.1, obtained here from `ZetaMajorant`.
- **Assembly.** [MertensResults](ShellAnalysis/MertensResults.lean) combines both transfers. [PaperV05](ShellAnalysis/PaperV05.lean) discharges the coefficient assumption in each.

### Choices in the formal proof

The proof follows the argument of paper v0.5 with some different intermediate parameters. The following choices are proved sufficient in Lean. The code does not certify each displayed intermediate constant in the manuscript.

1. In [§3.4](ShellAnalysis/BandRounding.lean) set $\ell=\lceil 3HV/J^2\rceil$, use $P^\ell$ as the modulus bound and take $v=\lfloor\ell(a-\log2)/(a+\log2)\rfloor$. This gives $(2P)^v\le(P/2)^\ell\le d$ directly. Use the integer distance $\lceil\exp(sHV/J)\rceil$. [Prime estimates](ShellAnalysis/PrimeBounds.lean), [decay](ShellAnalysis/BandDecay.lean) and [the combined budget](ShellAnalysis/BandBudget.lean) give one $R$ independent of $P,H,s$.
2. Put $a_0=H/m$, $J=\log H$, $V=\log J$. [The lower polynomial](ShellAnalysis/LowerStrip.lean) contains all primes with $\log p\le a_0(1-100V/J)$. Its squared coefficient norm is $O(J^3)$, and the order $\lfloor m(1+100V/J)\rfloor$ keeps the powered length at most $T$. Allocate half the threshold to this polynomial.
3. At ordinary levels, [the top strip](ShellAnalysis/OrdinaryTop.lean) is split into $\lceil V\rceil$ strips of log width at most $100a_0/J$. The thresholds $me^{-i}/4$ sum to at most $m/2$. At high levels, [the top strip](ShellAnalysis/HighTop.lean) is divided directly into dyadic pieces with floored integer endpoints and zero padding. [The reachability test](ShellAnalysis/HighRange.lean) proves the required $\sqrt P\ge H/V^5$ when $k\ge0.4$ and the piece can reach its threshold. [The high moment calculation](ShellAnalysis/HighCost.lean) uses $s=\tau+1/4$ there and $s=2$ for $k<0.4$.
4. For §6, [Truncated](ShellAnalysis/Truncated.lean) uses the fixed right line $c=21/20$ and height $x^2$. The error at half-integers is bounded by a constant, which suffices for the transfer. [Horizontal](ShellAnalysis/Horizontal.lean) bounds each integrand in absolute value by one. [LineShift](ShellAnalysis/LineShift.lean) uses the analytic continuation of $(s-1)\zeta(s)$ in the rectangle.
5. [ZetaDisk](ShellAnalysis/ZetaDisk.lean), [JensenLower](ShellAnalysis/JensenLower.lean) and [ZetaLower](ShellAnalysis/ZetaLower.lean) replace the global Hadamard product at low heights by local Poisson–Jensen on disks centred at $2+it$. RH supplies distance at least $1/Y$ to every zero. The disk estimates include $t=0$.

### How the proofs fit together

1. [Bump](ShellAnalysis/Bump.lean) uses Plancherel on a smooth compactly supported bump and a translate. Disjoint supports give exact vanishing. [Rescale](ShellAnalysis/Rescale.lean) dilates the squared transform to the desired height. This differs from the paper's sinc-squared kernel and does not reproduce its numerical constant.
2. [Expansion](ShellAnalysis/Expansion.lean), [Localization](ShellAnalysis/Localization.lean) and [Fourier](ShellAnalysis/Fourier.lean) expand the even power, remove distant products and bound each surviving weight. [Characters](ShellAnalysis/Characters.lean) instantiates the full normalized family of complex Dirichlet characters. [CloseProducts](ShellAnalysis/CloseProducts.lean) supplies the Rankin weights and connects the character bounds to the [finite counting proof](../Shell/Sizes.lean).
3. For shorter polynomials [ShortCoeffs](ShellAnalysis/ShortCoeffs.lean) groups complex coefficients by product. The diagonal calculation uses strict spacing for distinct positive integers at most $T$. [Markov](ShellAnalysis/Markov.lean) allows a different order and threshold for every polynomial.
4. [Tail](ShellAnalysis/Tail.lean) uses the ceiling and floor endpoints of (4.1). [BinCost](ShellAnalysis/BinCost.lean) proves the two scalar estimates for the logarithmic bins. [Bins](ShellAnalysis/Bins.lean) proves the first-moment inequality for Lebesgue measure, including ties at the thresholds. It applies this to Mathlib's `riemannZeta` and the norm of the complex Perron integrand.
5. [Dyadic](ShellAnalysis/Dyadic.lean) and [Vertical](ShellAnalysis/Vertical.lean) cover the interval up to $x^2$, including the last partial block. [Scale](ShellAnalysis/Scale.lean) proves the logarithmic growth comparisons. [Mertens](ShellAnalysis/Mertens.lean) absorbs the bounded error and block count. [Endpoint](ShellAnalysis/Endpoint.lean) defines $M(x)$ using Mathlib's Möbius function and extends the half-integer result to all sufficiently large real $x$.

### A concrete check beyond length T

[`Tests.long_instance`](Tests.lean) constructs every field of `Band` for $P=5$, $r=5$ and $T=3125/2$. The two primes are 3 and 5. The fifth power can reach $5^5=3125=2T$. The test uses two factors in the modulus, short order one and the elementary bound 2 for each character sum. It then applies the theorem to every choice of coefficients of modulus at most one. The deliberately loose choice $R=2\log 5$ checks consistency of the hypotheses in this example. It gives no uniform estimate for a growing band.

## Adapted sources

The [December repository](https://github.com/Visio-Vanitas/neg-moments-grh/tree/02b57c825391cb355bb86493d6c5e3498b312916/lean/Conjectures/NegMoments) contains Apache-2.0 code by community contributors. We adapted parts of caciniep’s `TruncatedPerronMobiusR` and haor’s `MertensLiouvilleRhClosure` and `EulerMaclaurinZetaDisk` in [PerronKernel](ShellAnalysis/PerronKernel.lean), [PerronSeries](ShellAnalysis/PerronSeries.lean), [LineShift](ShellAnalysis/LineShift.lean) and [ZetaDisk](ShellAnalysis/ZetaDisk.lean). Each file identifies its source and changes. See the upstream [licence](third_party/neg-moments-grh/LICENSE), [notice](third_party/neg-moments-grh/NOTICE) and [attributions](third_party/neg-moments-grh/ATTRIBUTION.md). None of the Mertens proofs use the December repository’s Mertens bound.

## Reproduce the checks

The [lightweight suite](../README.md) and this directory use separate Lean versions and build directories. This directory uses Lean and Mathlib **v4.37.0-rc2**, pinned to Mathlib commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`. Use a matching checkout with the precompiled imports. The following commands assume elan, Git and enough free space for several gigabytes of build files. Choose the checkout location before running them.

```sh
export MATHLIB_ROOT="$HOME/mathlib4-v4.37.0-rc2"
git clone --depth 1 --branch v4.37.0-rc2 https://github.com/leanprover-community/mathlib4.git "$MATHLIB_ROOT"
imports=$(awk '/^import Mathlib[.]/ {print $2}' lean/analysis/ShellAnalysis/*.lean | sort -u)
(
  cd "$MATHLIB_ROOT" &&
  printf '%s\n' "$imports" | xargs lake exe cache get
)
./lean/analysis/check.sh "$MATHLIB_ROOT"
```

If you already have the pinned checkout from the earlier round, the new §3.1 proof also needs `Mathlib.Combinatorics.Additive.PluenneckeRuzsa`. The import scan above includes it. To refresh just that dependency, run `lake exe cache get Mathlib.Combinatorics.Additive.PluenneckeRuzsa` in that checkout.

The script accepts the checkout as its first argument or through `MATHLIB_ROOT`. Alternatively, store the absolute Mathlib path on one line in the ignored file `lean/analysis/.lake/local-mathlib` and run `./lean/analysis/check.sh` from the repository root. The checker rebuilds the shared modules with the matching toolchain, then checks the analysis modules and [audits the axioms](ProjectAudit.lean) of every imported project declaration. A cold run on external storage can take several minutes. The three additional export replays in [`../replay.sh`](../replay.sh) cover the lightweight project only.
