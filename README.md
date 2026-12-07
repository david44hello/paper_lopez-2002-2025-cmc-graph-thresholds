# López's (2002/2025) Sharp Threshold Problem for Constant Mean Curvature Graphs Has a Negative Answer (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.02`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDF and LaTeX source lives on `main` and at the link below).

## Paper

- **Article:** *López's (2002/2025) Sharp Threshold Problem for Constant Mean Curvature Graphs Has a Negative Answer* (base edition `v1.03`)
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24909342
  - Zenodo (Version 1.03): https://doi.org/10.5281/zenodo.24909343

## What is in this repository

- [lean/](lean/) — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode) formalization of all 22 mapped mathematical claims in the paper, with zero custom Lean axioms, zero `native_decide`, and zero proof holes in `lean/LopezCMC/` or `lean/RegistrySolution.lean` (`lean/RegistryChallenge.lean` serves solely as statement-side Comparator scaffolding containing 10 deliberate `sorry` placeholders for the compared targets):
  - **Palomar Registry 10-target unconditional challenge ([lean/RegistryChallenge.lean](lean/RegistryChallenge.lean), `380` lines / `19.2` KiB, vs [lean/RegistrySolution.lean](lean/RegistrySolution.lean), [lean/comparator.json](lean/comparator.json)):** compares ten unconditional flagship declarations (`C01, C02, C04, C06, C09, C12, C13, C15, C17, C19`) from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with zero external mathematical hypotheses:
    - Non-vacuity check (`hemisphere_is_cmc1_sol`), Theorem 1.1(1) ellipse core (`thm_1_1_ellipse_core`), Theorem 1.1(2) real-analytic strictly convex Poisson-kernel family core (`thm_1_1_poisson_core`, proving `kappa > 0` without the paper's `1 + O(alpha^{1/2})` rate and computing overhang/energy on the mean-zero projection of `r_alpha`), Theorem 1.2(1) exact positive-kernel identity (`thm_1_2_positive_kernel`), Lemma 3.1(1) Jacobi eigenfunctions (`lem_3_1_jacobi_eigenfuncs`), Theorem 1.3 golden-ratio lower convex envelope (`thm_1_3_golden_envelope`) and coarea height ceiling + 8-digit certified `R_max` (`thm_1_3_golden_height_and_rmax`), Theorem 1.4 (`thm_1_4_circumradius_core`) and Appendix C (`app_c_elem_circumradius_core`) slice-adapted circumradius threshold cores surpassing `sqrt(3)/2`, and Lemma 5.1(1) half-cylinder PDE (`lem_5_1_half_cylinder_pde`).
  - **Companion 22-target full library (`lean/LopezCMC/Paper/Statements.lean` and [comparator/](comparator/)):** proves **16 of 22 mapped declarations** unconditionally (the ten targets above plus `thm_1_2_fourier_cancel`, `lem_2_1_pointwise_gradient`, `thm_2_3_shifted_transversality`, `sec_1_isoperimetric_chain`, `sec_6_barbosa_lower_branch`, `sec_7_width_necessity`) plus **6 of 22 mapped declarations** (`thm_1_1_ellipses_nonexistence`, `thm_1_1_poisson_nonexistence`, `thm_1_2_dichotomy`, `thm_1_3_golden_existence`, `thm_1_4_circumradius_existence`, `app_c_elem_circumradius_existence`) proved given project-specific `Prop` bridge hypotheses in `LopezCMC/Defs/ExternalInputs.lean` (excluded from `RegistryChallenge.lean`; in particular, the companion area and circumradius bridges directly assume `HasClassicalCMC1` from the corresponding height or slice inequalities, distinct from the classical elliptic PDE / surface-isoperimetry results cited in the paper to motivate them). Unmapped open problem: Conjecture 7.1 (`NC01`).
  - Includes the reading guide ([lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md)), claim map ([lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv)), audit notes ([lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md)), kernel axiom report ([lean/AUDIT.md](lean/AUDIT.md)), metadata ([lean/formalization.yaml](lean/formalization.yaml)), and verification script ([lean/scripts/check.sh](lean/scripts/check.sh)).
- [comparator/](comparator/) — companion 22-target `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 22 declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## Reproduction

```bash
cd lean
./scripts/check.sh
```

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
