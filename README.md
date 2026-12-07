# Sharp Guarantees for Layered Drafting, Penalized Nash Welfare, and Fixed-Agent Exact EF1 with EFkX

**Yuanhongde Wang** · December 7, 2026 · cs.GT · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24931478.svg)](https://doi.org/10.5281/zenodo.24931478)

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Verification results](scripts/results.txt) · [Build status](BUILD_STATUS.txt)

For additive valuations, EF1 permits the observer to choose one good to remove from an envied bundle. EFkX tests every choice of k goods for removal, including goods the observer values at zero. The manuscript studies complete allocations that achieve exact EF1 and approximations to EFkX. It builds on Algorithms 2 and 4 of Amanatidis, Korfiati, Matiatos, and Voudouris. [Original preprint, v1](https://arxiv.org/abs/2612.02868v1)

- **Layered drafting.** Theorem 2.1 gives the exact four-term infimum for every admissible threshold pair. At the recommended thresholds, one profile of identical positive rational valuations per approximation tolerance defeats every schedule and tie-breaking policy.
- **Penalized Nash welfare.** Theorem 3.1 gives a two-agent family whose unique global maximizer is complete. Every improving path from the unique best singleton matching reaches it. In the four-good integer example the EF2X factor is 100/127. One transfer achieves both conditions exactly and multiplies welfare by 2497/2500.
- **Fixed agents and deletions.** Theorem 4.1 enumerates bundles of at most 2k goods from each agent’s top 2kn, then completes on all original goods. This achieves exact EF1 and the penalized factor in polynomial bit time for fixed n and k. The four pairs with three or four agents and two or three deletions are covered. For three agents, existence of a simultaneous exact allocation already follows from complete EFX.

## Reproduce the checks

Run these commands from the repository root. The verification suite requires only the Python standard library. Use the normal interpreter with assertions enabled.

```bash
set -o pipefail
OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_probe.py | diff -u scripts/results.txt -
```

An empty diff and exit code zero reproduce the 25-line transcript. The suite enumerates deletion subsets, singleton matchings, reachable improving moves and partial assignments. An independent interval comparator checks small global optima. The public solver and its certificate suite are in [bounded_pnw.py](scripts/bounded_pnw.py) and [verify_probe.py](scripts/verify_probe.py).

To run the four-good example, use rows of nonnegative integers, fractions, or rational strings. The output gives each agent's zero-based good indices in input order by agent.

```bash
OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=scripts python3 - <<'PY'
from bounded_pnw import allocate

rows = [[100, 127, 1, 2], [1, 28, 11, 11]]
print([sorted(bundle) for bundle in allocate(rows, k=2)])
# [[0], [1, 2, 3]]
PY
```

The formal check uses Lean and Mathlib v4.33.1. The following command uses the prepared Mathlib environment and reads the proof from this repository. On another installation, substitute the path to a built Mathlib project at that version.

```bash
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/EfkxEf1FairAllocation.lean
```

Each theorem prints its axiom dependencies. The formal statements cover the threshold identities, branch order, finite rational inequalities, bundle cap and rank bound. The constructive and algorithmic proofs appear in the paper. [Lean source](lean/EfkxEf1FairAllocation.lean) · [Verified output](lean/verification.log)

Build the PDF with pdfLaTeX and BibTeX.

```bash
cd paper && pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex
```

## Citation and licenses

The paper and its source are © 2026 Yuanhongde Wang, licensed under CC BY 4.0. The verification software and accompanying software documentation use the MIT License. Zenodo DOI: [`10.5281/zenodo.24931478`](https://doi.org/10.5281/zenodo.24931478). [Paper license](paper/LICENSE) · [MIT license](LICENSE) · [Citation metadata](CITATION.cff) · [Zenodo metadata](.zenodo.json)
