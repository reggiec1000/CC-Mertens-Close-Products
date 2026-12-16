# Lean checks for the Mertens and additive energy papers

This directory partially formalizes [Paper 1 v0.8.15](../papers/Paper1_Mertens_Close_Products/CC-Mertens-Close-Products_v0.8.15.tex) and [Paper 2 v0.7](../papers/Paper2_Additive_Energy/CC-Additive-Energy-Smooth-Numbers_v0.7.tex). It also retains the two [v0.5 results](analysis/ShellAnalysis/PaperV05.lean).

## Paper 2

Lean covers all six numbered main results of Paper 2. [Theorem 1 on product sets](analysis/ShellAnalysis/Paper2Products.lean), Theorem 2 and Corollary 3 assume [Bourgain’s sum–product theorem](analysis/ShellAnalysis/Paper2Bourgain.lean). Its proof is outside this project. Theorems 4–6 use no additional hypotheses.

- §§3.1–3.2 establish the [Balog–Szemerédi–Gowers estimate](analysis/ShellAnalysis/Paper2BSG.lean), [choice of modulus](analysis/ShellAnalysis/Paper2Selection.lean) and [residue sets](analysis/ShellAnalysis/Paper2Section32.lean) without extra inputs.
- §§3.3–3.4 [apply Bourgain](analysis/ShellAnalysis/Paper2Section33.lean) and [count collisions](analysis/ShellAnalysis/Paper2Products.lean) to rule out excessive additive energy.
- [Lemma 2.4](analysis/ShellAnalysis/Paper2Wide.lean) is proved without additional hypotheses for every fixed $k>1$ and $C\ge1$. It includes the bounds up to $X^C$ and the weighted sum over smooth numbers.
- Assuming Bourgain, [Theorem 2](analysis/ShellAnalysis/Paper2WideDivisor.lean) holds for all $0<\alpha<1$ and [Corollary 3](analysis/ShellAnalysis/Paper2WideCorollary.lean) holds on every compact interval of $k>1$, with a single saving for all cutoffs and subsets in the interval. The [application to Paper 1](analysis/ShellAnalysis/Paper2.lean) is checked in the same development.
- [Theorem 4](analysis/ShellAnalysis/Paper2Local.lean) gives the local mean square for every fixed $k>1$, uniformly in the arcs and all complex coefficients of modulus at most one. It uses no additional hypotheses.
- [Theorem 5](analysis/ShellAnalysis/Paper2Point.lean) gives the pointwise bound for every fixed $k>2$ and bounded multiplicative coefficients, including the [Möbius function](analysis/ShellAnalysis/Paper2PointMobius.lean). Both forms of the bound use no additional hypotheses.
- [Theorem 6(i)](analysis/ShellAnalysis/Paper2Six.lean) bounds the fourth moment for arbitrary bounded coefficients and gives the energy saving for $k>2$, with matching exponents for $k\ge4$. [Theorem 6(ii)](analysis/ShellAnalysis/Paper2Moments.lean) covers every fixed real $p\ge2$ for bounded multiplicative coefficients.

Run `./lean/analysis/check-paper2.sh` from the repository root. See the [proof map and Mathlib setup](analysis/README.md#paper-2).

## Paper 1

[`V08.mertens_of_external`](analysis/ShellAnalysis/TheoremTwo08.lean) proves that for some $C>0$ and every sufficiently large real $x$,
$$
 |M(x)| \le \sqrt{x}\exp\!\left(C\frac{\sqrt{\log x}}{(\log\log x)^{3/2}}\right).
$$

**Four inputs to this theorem.** Lean takes Mathlib’s Riemann hypothesis, the [zeta majorant of Lemma 2.1](analysis/ShellAnalysis/PaperV05.lean), [Bourgain’s sum–product theorem](analysis/ShellAnalysis/Paper2Bourgain.lean) and the [multiplicative large sieve](analysis/ShellAnalysis/PrimitiveSieve08.lean) as explicit inputs. Lean derives Paper 1’s Theorem 2 from the last two. The proof uses no Dirichlet GRH hypothesis.

**Sharp coefficient, §§6–8.** [`V08.sharp_mertens_of_external`](analysis/ShellAnalysis/ShortTransfer08.lean) gives $C=C_*+\epsilon$ for every $\epsilon>0$. Lean derives the [mixed moments](analysis/ShellAnalysis/JointMixed08.lean), the [probability bound](analysis/ShellAnalysis/SharpTail08.lean) for the §8.3 profile, the [first moment](analysis/ShellAnalysis/SharpFirst08.lean) and the final bound in succession.

**Conductor ranges in §§6.1–6.2.** At length at most $T$, [`mixed_moments_zero`](analysis/ShellAnalysis/JointMixed08.lean) needs only the band and parameter conditions. For $0<\eta<1/2$, [`mixed_moments_below_half`](analysis/ShellAnalysis/ShiftTransfer08.lean) uses the multiplicative large sieve alone as an external result. In this range one may choose $\eta<\theta<1/2$, where $T^\theta$ is the upper bound on the residue moduli. [`shift_below_half`](analysis/ShellAnalysis/ShiftResidue08.lean) covers all integer shifts at such a modulus exponent.

**Large conductors.** For $1/2\le\eta<66/107$, [`discrepancy_of_pascadi`](analysis/ShellAnalysis/PasDiscrepancy08.lean) proves the required saving after removing the small conductors, assuming a [specialization](analysis/ShellAnalysis/PasInput08.lean) of [Pascadi’s Theorem 4.2](https://doi.org/10.1112/S0010437X2500747X). The external theorem itself remains unproved in this development. Lean derives the [full fixed-margin residue estimate](analysis/ShellAnalysis/PasTransfer08.lean) using that theorem and the multiplicative large sieve.

**Tapered majorant and prime bands.** Using RH and the two zero estimates below, Lean proves a [variant of §7](analysis/ShellAnalysis/TaperFormula08.lean) for the §8.3 gamma profile. It uses $\max(0,\log(1/s)-2)$ in place of the paper’s integral multiplier. The proof checks the [cost and higher powers](analysis/ShellAnalysis/TaperBudget08.lean), the [prime coefficients](analysis/ShellAnalysis/TaperLinear08.lean), the [grid](analysis/ShellAnalysis/TaperGrid08.lean) and the [exact split at its boundary](analysis/ShellAnalysis/TaperPartition08.lean).

**Prime variance in §6.** [`gamma_prime_variance`](analysis/ShellAnalysis/PrimeVariance08.lean) proves the limiting variance for the actual gamma coefficients on every fixed band, including bands starting at zero. It uses the [first Mertens estimate](analysis/ShellAnalysis/PrimePsi08.lean), proved here from factorial valuations and Chebyshev’s bound. The variance theorem has no extra hypotheses.

**Short prime sums in §6.3.** [`gamma_short_budget`](analysis/ShellAnalysis/ShortBudget08.lean) proves the decomposition, lengths, thresholds and factorial bounds for the remaining polynomial. The [proof map](analysis/README.md#short-prime-sums) explains the variant used for the last strip. Lean now [builds the bands](analysis/ShellAnalysis/ShortTransfer08.lean) from RH and the two estimates for sums over zeros.

**Scope of the sharp result.** [Theorem 1 and Corollary B.3](analysis/ShellAnalysis/ShortTransfer08.lean) are conditional Lean proofs with six explicit hypotheses. These are RH, the two uniform estimates below, Bourgain’s sum–product theorem, the multiplicative large sieve and the specialization of Pascadi’s estimate. No result from either paper is a separate hypothesis. The inputs themselves remain unproved here. [`sharp_mertens_decimal`](analysis/ShellAnalysis/ShortTransfer08.lean) allows the coefficient $3.72945315$ for sufficiently large $x$, with no numerical threshold for $x$.

**Appendix A.1.** [`V08.majorant_of_zero_formulas`](analysis/ShellAnalysis/MajorantTransfer08.lean) derives the prime-power inequality from RH and [two uniform estimates for sums over zeros](analysis/ShellAnalysis/MajorantZeros08.lean). The proof checks the Fourier kernel, the coefficients with their signs, and the bounded contribution at displacement 2. [`V08.mertens_of_zero_formulas`](analysis/ShellAnalysis/MajorantTransfer08.lean) uses those estimates in place of the zeta majorant. The two estimates remain unproved here, including their uniform error bounds.

**Paper 1, Theorem 2.** Write $H=\log T$, $J=\log H$ and $k=J/\log P$.

- [`theorem2_small_excess`](analysis/ShellAnalysis/BandIntegral08.lean) proves the integral bound for $0\le E\le kH/J$ on the full $k$ interval without extra hypotheses.
- [`theorem2_critical`](analysis/ShellAnalysis/CriticalIntegral08.lean) proves the bound for $0\le E\le\delta kH$ with a fixed $\delta>0$ on $2/5\le k\le3/5$. The sole external input is [Bourgain’s theorem](analysis/ShellAnalysis/Paper2Bourgain.lean). The proof goes from the integral through the [weighted pairs](analysis/ShellAnalysis/BandPairs08.lean), [common factors](analysis/ShellAnalysis/CancelWeight08.lean) and [character sums](analysis/ShellAnalysis/NearbyCharacters08.lean) to Paper 2.
- [`lower_nearby`](analysis/ShellAnalysis/TheoremTwo08.lean) proves the unequal-product estimate for $1/J\le k<2/5$ from the multiplicative large sieve. This [variant of §4.3](analysis/ShellAnalysis/LowerMoment08.lean) takes divisors with a fixed number of prime factors and allows $E\le kH/100$.
- **[`V08.theorem2`](analysis/ShellAnalysis/TheoremTwo08.lean)** combines the ranges. One pair of constants $\delta,C>0$ works on $1/J\le k\le3/5$, $0\le E\le\delta kH$. The moment estimate itself uses neither RH nor the zeta majorant.

| Other v0.8 results | Scope of the Lean check |
|---|---|
| [Proposition 3.1 and the critical character sum](analysis/ShellAnalysis/Paper2.lean) | From Bourgain via Paper 2 Theorem 1. Includes principal characters and integer rounding. |
| [Lemma 6.2](analysis/ShellAnalysis/Dispersion07.lean) | The seven inequalities for Pascadi's parameter range. |
| [The coefficient calculation](analysis/ShellAnalysis/Coefficient08.lean) | Exact profile integrals, scalar optimization and $3.72945314<C_*<3.72945315$. |
| [Appendix B](analysis/ShellAnalysis/Shell07.lean) | Dyadic bound at the same order. [`sharp_dyadic_of_external`](analysis/ShellAnalysis/ShortTransfer08.lean) gives Corollary B.3 with $2C_*+\epsilon$ under the same six hypotheses as the sharp bound. |

See the [proof map and remaining hypotheses](analysis/README.md) for the precise boundary. The full Shell conjecture remains open in this development.

## Run the checks

From the repository root, run

```sh
./lean/check.sh
```

The script finds elan in `~/.elan/bin`. On another machine, install [elan](https://github.com/leanprover/elan) first. These finite checks use Lean 4.37.0 and only its bundled libraries. The first run may download the pinned toolchain. All check scripts default to one Lean worker.

The script builds with warnings treated as errors, checks [26 examples](Tests.lean), audits the proof dependencies in every imported project module, replays the modules with Lean’s kernel and runs [a small example](Explore.lean). A failed step returns a nonzero exit code. [Audit.lean](Audit.lean) permits only `propext`, `Classical.choice` and `Quot.sound`. In particular a proof using `sorryAx` will fail. Hypotheses in a theorem’s statement are still inputs to that theorem.

To include the separate real and complex analysis proofs, follow the [Mathlib setup](analysis/README.md) and run `./lean/analysis/check.sh`. The two builds have separate output directories.

### Try a specific pair

```sh
./lean/check.sh 31 2 1 529 2
```

The five inputs are the band ceiling `P`, the number of prime factors `r`, the modulus factor count `ell`, the larger product `n` and the maximum gap `D`. These are also the defaults. In this case the only smaller product is $527=17\cdot31$, two below $529=23^2$. The two eligible moduli give the same candidate twice. Expect the following lines.

```text
Distinct smaller products   [527]
Candidate occurrences       [527, 527]
  g=1  d=17  h=2  candidate=527
  g=1  d=31  h=2  candidate=527
Distinct product count      1 ≤ 2
Upper bound with orderings  4
```

The list of candidates can include extra integers. The bound permits both these extras and repetitions. The demo uses exhaustive enumeration and is intended for small inputs. To try more examples after the build, run from `lean/` with Lake on your PATH.

```sh
lake env lean --run Explore.lean 31 2 1 530 3
```

### Replay the exported proofs

```sh
./lean/replay.sh
```

This optional script exports selected finite results and their dependencies, then runs the bundled paranoid Lean kernel, lean4lean and Nanoda on the same export. The script lists the exact roots. Nanoda uses the same three-axiom allowlist. The export stays under the ignored `.lake/` directory. These checks verify proof terms. They cannot establish whether a statement faithfully captures a step in the paper.

## Lightweight proofs for the earlier v0.5 argument

For natural numbers $P>1,r,\ell,n,D$, the main executable theorem assumes
$$
2^r D P^\ell \le P^r.
$$
This sufficient size condition ensures at least $\ell$ factors remain in the smaller product after cancelling the gcd. The demo rejects parameters that fail this test. Failure of the condition gives no conclusion.

Fix the larger integer $n$. Count distinct $m$ in $[n-D,n)$ that are products of $r$ primes in $(P/2,P]$. Let $\mathcal D$ be all products of $\ell$ primes in the same band. Repeated factors are allowed. Lean bounds the count by
$$
\sum_{\substack{1\le g\le D\\g\mid n}}\ \sum_{d\in\mathcal D}
\#\{1\le h\le\lfloor D/g\rfloor:\ (h,d)=1,\ n/g\equiv h\pmod d\}.
$$
For a collection of distinct ordered smaller tuples, multiply this bound by $r!$. The proof orients each unequal pair with the larger integer first. It is an unweighted statement at fixed $n$.

| v0.5 step | Lean entry point | Scope |
|---|---|---|
| §3.2 cancellation | [ClosePairs.reduce](Shell/ClosePairs.lean) | Cancels the actual gcd, proves coprimality, the offset bound and recovery of the pair. |
| §3.2 divisor | [Bridge.witness](Shell/Bridge.lean) | Uses [factor splitting](Shell/Factors.lean) and [divisor selection](Shell/Divisors.lean) to produce a valid modulus with size bounds. |
| §3.2 counting | [Bridge.close_count](Shell/Bridge.lean), [Examples.verified_count](Shell/Examples.lean) | Proves the overcount inequality and verifies the prime and product enumerators. [Counting](Shell/Counting.lean) also handles a fixed reduced left product. |
| §3.2 multiplicity | [Ordered.ordered_count](Shell/Ordered.lean) | Combines the progression count with the [factorial bound](Shell/Multiplicity.lean), including repeated primes. |
| §3.2 all pairs | [Aggregate.total_sum](Shell/Aggregate.lean) | Sums over cancelled positions and reduced congruence classes. Handles equal products and both orders of unequal pairs. |
| §3.3 | [Rankin.products_le, above_sum_le](Shell/Rankin.lean) | Rankin bound over distinct products with a finite Euler product. Includes moduli divisible by a given factor. |
| §3.4 fixed modulus | [FixedModulus.one_class](Shell/FixedModulus.lean) | Uses [orthogonality](Shell/Orthogonality.lean), [power expansion](Shell/Power.lean), [coefficient norm](Shell/Coefficients.lean) and [diagonal extraction](Shell/Moment.lean) with prime character bounds as inputs. |
| §3.4 aggregation | [Sizes.weighted](Shell/Sizes.lean), [CloseMoment.weighted](Shell/CloseMoment.lean) | Proves the weighted pair bound and verifies sufficient size conditions, including rounding the real band endpoints. |
| §§3.4–5 | [Normalized margins](Shell/Exponents.lean) | Checks the normalized algebraic margins with a common positive error allowance for each fixed $0<\tau<1/4$. [Margins](Shell/Margins.lean) retains earlier checks for comparison. |
| §5 | [Bins.moment_le](Shell/Bins.lean) | Finite weighted first moment from strict tail bounds and top coverage. This handles ties and zero steps. |

All theorem names above start with `Shell.`. [Shell.lean](Shell.lean) imports the proof library. [Finite.lean](Shell/Finite.lean) supplies finite sums over ordered rings. The regression tests instantiate the moment step with the two real characters modulo three. For $P=31,r=2,D=2$ the tests check that there are 49 close ordered pairs in the full square and that the counting theorem gives the upper bound 90.
