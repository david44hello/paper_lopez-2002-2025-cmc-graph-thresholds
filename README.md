# López's (2002/2025) Sharp Threshold Problem for Constant Mean Curvature Graphs Has a Negative Answer

**Author:** Dave Goel  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/PUBEN.QPOIR  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550612  

## Paper (v3)

- **Manuscript (26 pages):** [`Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3.pdf`](Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3.pdf)
  - Hexagon Math: https://hexagonmath.org/2612.00666 (`hexagon:2612.00666`)
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24909342
- **Single-source LaTeX:** [`tex/Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3.tex`](tex/Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3.tex) (self-contained; compiles with standard `pdflatex` + `tikz`/`pgfplots`, no external figure files)

## Summary

Problem 4.1 of Rafael López's 2025 open-problems survey (*Recent Advances in Differential Geometry and Related Areas*, Contemp. Math. **821**, Amer. Math. Soc., 2025; https://arxiv.org/abs/2505.01143), growing out of Ripoll (2001) and López (2002), asks whether the classical zero-boundary Dirichlet problem for graphs of constant mean curvature $H \neq 0$ over a bounded convex planar domain $\Omega \subset \mathbb{R}^2$ always admits a solution under each of the sharp round-disk thresholds on area ($|\Omega|H^2 < \pi$), perimeter ($L(\Omega)|H| < 2\pi$), or diameter ($\operatorname{diam}(\Omega)|H| < 2$).

- **Complete negative resolution of all three parts of Problem 4.1:** Explicit real-analytic strictly convex domains satisfy all three strict round-disk bounds simultaneously yet admit no classical solution, and even near-circular ellipses of area strictly below $\pi/H^2$ refute the area threshold.
- **Sharp first-order near-disk solvability dichotomy:** An exact positive-kernel identity proves that every smooth non-circular first-order deformation of the unit disk immediately loses classical solvability at fixed area.
- **Self-contained elementary non-existence method:** Uses shifted-origin radial-graph projection and classical elliptic regularity alone, with no geometric measure theory.
- **New positive existence bounds:** A golden-ratio coarea height bound raises the guaranteed convex-domain area existence threshold by $45.4\%$, from $\pi/2$ to $0.72711697\ldots\,\pi$, and a slice-adapted barrier certifies existence whenever the circumradius satisfies $R_{\mathrm{circ}}(\Omega)|H| < 0.87792173\ldots$, surpassing the classical $\sqrt{3}/2 \approx 0.866025$ limit imposed by the half-cylinder height ceiling $1/(2|H|)$.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_lopez-2002-2025-cmc-graph-thresholds/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-07-000023` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000023&version=1 registers 10 selected statements, for steps of Theorems 1.1 to 1.4, Lemmas 3.1 and 5.1, Appendix C, and the unit disk as an example, on tag https://github.com/david44hello/paper_lopez-2002-2025-cmc-graph-thresholds/tree/v2.02/lean ). 16 of 22 checked statements are proved unconditionally (explicit computations for Theorem 1.1, Lemmas 3.1 and 5.1, and Sections 4 and 7, the positive kernel in Theorem 1.2, the convex envelope and the constant in Theorem 1.3, the constants in Theorem 1.4 and Appendix C, and single proof steps stated from earlier steps of this paper or from cited inequalities, namely for the height bound in Theorem 1.3, Lemma 2.1, Theorem 2.3, and Sections 1 and 6), and 6 (non-existence for both families in Theorem 1.1, the dichotomy in Theorem 1.2, and existence in Theorems 1.3 and 1.4 and in Appendix C) are proved from estimates and solvability statements for the curvature equation that this paper proves by hand, in part from cited results, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Theorem 1.2, Theorem 1.3, and Theorem 1.4 are not formalized as stated.

Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).

## Contents

- `Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3.pdf` — the paper (v3, 26 pages; Hexagon Math https://hexagonmath.org/2612.00666, Zenodo all versions https://doi.org/10.5281/zenodo.24909342).
- `tex/Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3.tex` — self-contained LaTeX source (v3; all TikZ/pgfplots figures inlined).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — full 22-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3.pdf`, `tex/Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3.tex`):** All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:27:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
