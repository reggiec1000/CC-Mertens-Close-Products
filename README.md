# Close prime products, the Mertens function and the additive energy of smooth numbers

This repository holds two preprints and a companion note by Craig Colenso, together with the Lean 4 formalization that checks them.

| | Document | Folder |
|---|---|---|
| Paper 1 | *Moments beyond length T by counting close prime products, and a bound for the Mertens function* (version 1.0.1, 29 pp.), [doi:10.5281/zenodo.25299932](https://doi.org/10.5281/zenodo.25299932) | [`paper1/`](paper1/) |
| Paper 2 | *Additive energy of product sets and of very smooth numbers* (version 1.0.1, 15 pp.), [doi:10.5281/zenodo.25300101](https://doi.org/10.5281/zenodo.25300101) | [`paper2/`](paper2/) |
| Shell note | *The Shell conjecture: status report, December 2026* (version 1.0.1, 12 pp.), [doi:10.5281/zenodo.25300285](https://doi.org/10.5281/zenodo.25300285) | [`shell_note/`](shell_note/) |
| Lean 4 | The formal checks of both papers | [`lean/`](lean/) |

All three documents are preprints and have not yet been peer reviewed.

## Results

- **Paper 1.** Assuming the Riemann hypothesis,
  |M(x)| ≤ √x · exp((C\* + o(1)) · √(log x) / (log log x)^{3/2}), with C\* = 3.7294531…
  The leading constant is explicit but not effective: the o(1) comes with no rate and no explicit x₀.
- **Paper 2.** These results are unconditional.
  - For every fixed k > 1, the y-smooth integers up to X with y = (log X)^{k+o(1)} have additive energy at most Ψ(X, y)³X^{−ρ} for some ρ > 0.
  - For fixed k > 2, the exponent can be taken to be min(1/k, (k−2)/(2k)) − o(1). This is the correct order for k ≥ 4.
- **Shell note.** The Shell conjecture is an equivalent quadratic-form formulation of a polylogarithmic bound for the Mertens function. The note reports its status. The conjecture remains open.

## What Lean checks

**Paper 1.** The theorems are in [`lean/analysis/ShellAnalysis/ShortTransfer08.lean`](lean/analysis/ShellAnalysis/ShortTransfer08.lean):
- `V08.sharp_mertens_of_external` proves Theorem 1 with the coefficient C\* + ε. The file also shows that 3.72945314 < C\* < 3.72945315.
- `V08.sharp_mertens_decimal` proves the same bound with the coefficient 3.72945315, for all sufficiently large x.
- `V08.sharp_dyadic_of_external` proves Corollary B.3.

They take six hypotheses. Each is an explicit argument, not an axiom:

1. `RiemannHypothesis`, as stated in Mathlib.
2. `CompletedComparison`, in `MajorantZeros08.lean`: the Hadamard product comparison, which is classical.
3. `WeilEstimate`, in `MajorantZeros08.lean`: the Guinand–Weil explicit formula, with a uniform error. This is classical.
4. `Paper2.Bourgain`, in `Paper2Bourgain.lean`: Bourgain's sum–product theorem in Z/qZ.
5. `V08.MultiplicativeLargeSieve`, in `TheoremTwo08.lean`: the multiplicative large sieve.
6. `V08.Pascadi`, in `PasInput08.lean`: a restriction of Pascadi, *Compositio Math.* 161 (2025), Theorem 4.2.

No result of either paper is assumed. Every result of Paper 2 that Paper 1 uses is proved in the same development.

**Paper 2.** All six main results are checked:
- With no hypothesis: Lemma 2.4 (`Paper2.smooth_count_full`) and Theorems 4–6 (`Paper2.local_mean_square`, `Paper2.pointwise_bound`, `energy_bound`, `moment_bound`).
- From Bourgain's theorem only: Theorem 1 (`Paper2.product_sets`), Theorem 2 (`divisor_closed_full`) and Corollary 3 (`corollary3_full`, `corollary3_compact`).

**Axioms.** `lean/analysis/check.sh` builds everything and then audits the axioms of every project declaration the final theorems use (`ProjectAudit.lean`, `Audit.lean`).

Paper 1 §1.4 and Paper 2 §1.5 say exactly what is and is not formalized, and where the formal proof takes a slightly different route from the text.

## Building the Lean checks

The checks in `lean/analysis` use Lean and Mathlib **v4.37.0-rc2**, pinned to Mathlib commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`. You need elan, Git and several gigabytes of free space. From the repository root:

```sh
export MATHLIB_ROOT="$HOME/mathlib4-v4.37.0-rc2"
git clone --depth 1 --branch v4.37.0-rc2 https://github.com/leanprover-community/mathlib4.git "$MATHLIB_ROOT"
imports=$(awk '/^import Mathlib[.]/ {print $2}' lean/analysis/ShellAnalysis/*.lean | sort -u)
( cd "$MATHLIB_ROOT" && printf '%s\n' "$imports" | xargs lake exe cache get )
./lean/analysis/check.sh "$MATHLIB_ROOT"           # both papers
./lean/analysis/check.sh --paper2 "$MATHLIB_ROOT"  # Paper 2 only
```

[`lean/analysis/README.md`](lean/analysis/README.md) is the developer's guide to the files and the proof map. Its links to the papers point to the development repository; the papers themselves are in `paper1/` and `paper2/` here.

## Third-party code

Four Lean modules used by Paper 1 adapt proofs released under the Apache License 2.0 by contributors to `CGandGameEngineLearner/goldbach-proofs`, via `Visio-Vanitas/neg-moments-grh`. These are `ZetaDisk`, `PerronSeries`, `LineShift` and `PerronKernel` in `lean/analysis/ShellAnalysis/`. Each file names its source. The licence, notice and attribution are in [`lean/analysis/third_party/neg-moments-grh/`](lean/analysis/third_party/neg-moments-grh/).

## AI assistance

Craig Colenso directed this work. The arguments were developed, checked and written up with two AI systems, GPT (OpenAI) and Claude (Anthropic), which also checked each other's work. GPT wrote the Lean formalization. The author reviewed the content and is responsible for the papers.

## Licence

- **Lean code and scripts:** Apache License 2.0 ([`LICENSE`](LICENSE)).
- **Papers and note** (PDF, LaTeX and Markdown sources): Creative Commons Attribution 4.0 International (CC BY 4.0).

## Contact

Craig Colenso, craigcolenso@gmail.com
