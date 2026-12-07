# López's (2002/2025) Sharp Threshold Problem for Constant Mean Curvature Graphs Has a Negative Answer

**Author:** Dave Goel  
**Version:** 2.00 (December 7, 2026; 26 pages; first version December 6, 2026)  
**Lean 4 formalization & Palomar registration:** `v2.00` (December 7, 2026; `PALOMAR-2026-12-07-000023` v1)

## Paper (Version 2.00)

- **Manuscript (26 pages):** [`lopez_cmc_thresholds_v2.00_99830ad3.pdf`](lopez_cmc_thresholds_v2.00_99830ad3.pdf)
  - Hexagon Math: https://hexagonmath.org/2612.00666 (`hexagon:2612.00666`)
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24909342
  - Zenodo (Version 2.00): https://doi.org/10.5281/zenodo.24921366
- **Single-source LaTeX:** [`tex/main.tex`](tex/main.tex) (self-contained; compiles with standard `pdflatex` + `tikz`/`pgfplots`, no external figure files)

## Summary

Problem 4.1 of Rafael López's 2025 open-problems survey (*Recent Advances in Differential Geometry and Related Areas*, Contemp. Math. **821**, Amer. Math. Soc., 2025; https://arxiv.org/abs/2505.01143), growing out of Ripoll (2001) and López (2002), asks whether the classical zero-boundary Dirichlet problem for graphs of constant mean curvature $H \neq 0$ over a bounded convex planar domain $\Omega \subset \mathbb{R}^2$ always admits a solution under each of the sharp round-disk thresholds on area ($|\Omega|H^2 < \pi$), perimeter ($L(\Omega)|H| < 2\pi$), or diameter ($\operatorname{diam}(\Omega)|H| < 2$).

- **Complete negative resolution of all three parts of Problem 4.1:** Explicit real-analytic strictly convex domains satisfy all three strict round-disk bounds simultaneously yet admit no classical solution, and even near-circular ellipses of area strictly below $\pi/H^2$ refute the area threshold.
- **Sharp first-order near-disk solvability dichotomy:** An exact positive-kernel identity proves that every smooth non-circular first-order deformation of the unit disk immediately loses classical solvability at fixed area.
- **Self-contained elementary non-existence method:** Uses shifted-origin radial-graph projection and classical elliptic regularity alone, with no geometric measure theory.
- **New positive existence bounds:** A golden-ratio coarea height bound raises the guaranteed convex-domain area existence threshold by $45.4\%$, from $\pi/2$ to $0.72711697\ldots\,\pi$, and a slice-adapted barrier certifies existence whenever the circumradius satisfies $R_{\mathrm{circ}}(\Omega)|H| < 0.87792173\ldots$, surpassing the classical $\sqrt{3}/2 \approx 0.866025$ limit imposed by the half-cylinder height ceiling $1/(2|H|)$.

## Lean 4 Formalization & Palomar Registration

- **Palomar Registry Entry (`PALOMAR-2026-12-07-000023` v1, automated review: no problems identified — 0 blockers, 0 warnings, 0 comments):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000023&version=1 (registered snapshot: tag [`v2.02`](https://github.com/david44hello/paper_lopez-2002-2025-cmc-graph-thresholds/tree/v2.02), commit `e2d7e0ee8e63f288fe98487ccdbaa7e2e119c5d3`)
  - Registers all ten flagship unconditional theorems (`hemisphere_is_cmc1_sol`, `thm_1_1_ellipse_core`, `thm_1_1_poisson_core`, `thm_1_2_positive_kernel`, `lem_3_1_jacobi_eigenfuncs`, `thm_1_3_golden_envelope`, `thm_1_3_golden_height_and_rmax`, `thm_1_4_circumradius_core`, `app_c_elem_circumradius_core`, and `lem_5_1_half_cylinder_pde`) proved in Lean 4.35.0 from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `sorry`, and zero `native_decide`, checked with `lake comparator` using `nanoda 0.4.32` and `con-ron`.
  - In `thm_1_1_poisson_core`, the compared theorem proves positive curvature (`kappa > 0`; the paper's `1 + O(alpha^{1/2})` curvature rate lies outside its scope) and computes the overhang and Dirichlet energy from the mean-zero projection of `r_alpha` via the `m >= 1` Fourier multiplier `dtnOp`.
- **[lean/](lean/)** (tagged snapshot: [`v2.00/lean`](https://github.com/david44hello/paper_lopez-2002-2025-cmc-graph-thresholds/tree/v2.00/lean)) — Lean 4.35.0 formalization (library `LopezCMC`, Mathlib `v4.35.0`): 22 mapped declarations (16 unconditional declarations from Lean's three standard axioms alone — including all ten registered theorems plus `thm_1_2_fourier_cancel`, `lem_2_1_pointwise_gradient`, `thm_2_3_shifted_transversality`, `sec_1_isoperimetric_chain`, `sec_6_barbosa_lower_branch`, and `sec_7_width_necessity` — plus 6 companion declarations for the classical CMC-1 existence and non-existence conclusions of Theorems 1.1, 1.2(2), 1.3(2), 1.4, and Appendix C proved given explicit project-specific `Prop` elliptic PDE and surface-isoperimetry solvability bridge hypotheses in `LopezCMC/Defs/ExternalInputs.lean`, clearly distinct from the classical literature results cited in the paper to motivate them). Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — 22-target full-library `lake comparator` challenge and configuration. See [comparator/README.md](comparator/README.md).

## Contents

- `lopez_cmc_thresholds_v2.00_99830ad3.pdf` — standalone focused paper (version 2.00, 26 pages; Hexagon Math https://hexagonmath.org/2612.00666, Zenodo https://doi.org/10.5281/zenodo.24921366, all versions https://doi.org/10.5281/zenodo.24909342).
- `tex/main.tex` — self-contained LaTeX source (version 2.00; all TikZ/pgfplots figures inlined).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — full 22-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`lopez_cmc_thresholds_v2.00_99830ad3.pdf`, `tex/main.tex`):** All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
