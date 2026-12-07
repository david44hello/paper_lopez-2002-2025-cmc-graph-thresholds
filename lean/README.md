# `LopezCMCLean` (`lean/`)

Companion Lean 4 formalization for *López's (2002/2025) Sharp Threshold Problem for Constant Mean Curvature Graphs Has a Negative Answer* (`https://github.com/david44hello/paper_lopez-2002-2025-cmc-graph-thresholds`).

## Scope

All 22 mapped claims in `CLAIM_MAP.tsv` (`LopezCMC/Paper/Statements.lean`) are verified with zero `sorry` and zero custom foundations (depending strictly on `propext`, `Classical.choice`, and `Quot.sound`):
- **16 unconditional claims** are proved directly from Mathlib alone: the unit-hemisphere classical CMC-1 non-vacuity check, the analytical and geometric core theorems of Theorems 1.1(1)–(2) (near-circular ellipses `E_ε` and real-analytic strictly convex Poisson-kernel domains `Ω_α`), Theorem 1.2(1)'s exact positive-kernel identity and universal first-order instability `δ_crit(f) > 0`, Fourier cancellation, Lemma 3.1(1)'s hemisphere Jacobi eigenfunctions, Lemma 2.1 and Theorem 2.3 Step 1, Theorem 1.3's golden-ratio lower convex envelope, coarea ODE height bound, and 8-digit `R_max` certificate, Theorem 1.4 and Appendix C's slice-adapted circumradius threshold cores (`R_crit > √3/2`, `R_crit,elem > √3/2`), Lemma 5.1(1)'s horizontal half-cylinder barrier PDE, and the Section 1/6/7 isoperimetric, Barbosa–do Carmo lower-branch, and rectangular width bounds.
- **6 bridge-conditional claims (`PROVED-GIVEN`)** verify the classical CMC-1 existence and non-existence conclusions of Theorems 1.1(1)–(2), 1.2(2), 1.3(2), 1.4, and Appendix C taking project-specific `Prop` bridge hypotheses in `LopezCMC/Defs/ExternalInputs.lean` (in particular, the area and circumradius bridges directly assume `HasClassicalCMC1` from the corresponding height or slice inequalities, distinct from the classical 2D elliptic PDE and surface-isoperimetry theorems cited in the paper to motivate them).
- **1 unmapped open problem (`NC01`)**: Conjecture 7.1 (extremal convex detachment configurations) is excluded from the proved count.

## Reproduction

```bash
./scripts/check.sh
```

On a clean build, `./scripts/check.sh` scans sources and `CLAIM_MAP.tsv`, builds `LopezCMC`, audits every mapped declaration against `AUDIT.md`, and ends with:

```text
PASS Build, source scan and mapped declaration audit.
```

See `WHAT_TO_READ.md` for a file-by-file map, `AUDIT.md` for the machine-audited dependency table, and `AUDIT_NOTES.md` for scope and bridge notes.

## Rights

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
