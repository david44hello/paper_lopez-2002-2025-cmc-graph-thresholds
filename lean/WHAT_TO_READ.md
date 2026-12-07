# What to Read (`LopezCMCLean`)

A guide to the Lean 4 formalization of *López's (2002/2025) Sharp Threshold Problem for Constant Mean Curvature Graphs Has a Negative Answer*.

## 1. Definitions (`LopezCMC/Defs/`)
- `LopezCMC/Defs/NearDisk.lean`: classical normalized CMC-1 Dirichlet problem (`IsClassicalCMC1Sol`, `HasClassicalCMC1`, `hemisphereGraph`), polar domains (`polarDomain`, `polarArea`, `polarPerim`, `polarCurvature`, `distSq2D`), explicit counterexample families (`ellipseDomain`, `ellipseRadius`, `poissonKernel`, `poissonRadius`), Fourier coefficients and hemisphere Jacobi DtN operator (`dtnOp`, `muMinus`, `lambdaArea`, `deltaCrit`, `posKernel`), and exact hemisphere Jacobi eigenfunctions (`jacobiRadial`, `jacobiEigenfunc`).
- `LopezCMC/Defs/Thresholds.lean`: golden-ratio coarea definitions (`uStar`, `phiCoarea`, `phiEnv`, `psiHeight`, closed-form `Rmax`), slice-adapted circumradius definitions (`etaCirc`, `cCirc`, `betaCirc`, `Lseg`, `Aseg`, `LsegAt`, `AsegAt`, `etaCircExt`), and horizontal half-cylinder barrier (`halfCylCap`).
- `LopezCMC/Defs/ExternalInputs.lean`: the 6 explicit named `Prop` bridge hypotheses (zero custom Lean declarations; each enters as an explicit hypothesis to the corresponding theorem in `Paper/Statements.lean`):
  - `NearDiskEllipseBridgeProp` (`C03`) & `NearDiskPoissonBridgeProp` (`C05`): shifted-origin Krylov–Nirenberg–Schauder bootstrap & `W^{2,4} ↪ C^{1,1/2}` flux-overhang expansion (Gilbarg–Trudinger 2001 Thms. 6.6, 6.14, 9.31, 12.4; Ripoll 2001).
  - `NearDiskDichotomyBridgeProp` (`C07`): near-disk flux-overhang non-existence & Lyapunov–Schmidt / IVT / degree-1 covering existence (Gilbarg–Trudinger 2001; López–Montiel 1996).
  - `GoldenExistenceBridgeProp` (`C14`): convex continuity-exhaustion, Sard–coarea, and planar isoperimetry existence bridge (Gilbarg–Trudinger 2001 Thms. 6.6, 6.14, 13.8; Lemma 5.1(2)).
  - `CircumradiusExistenceBridgeProp` (`C16`): slice-adapted continuity-exhaustion & Barbosa–do Carmo (1978) surface-isoperimetry bridge.
  - `ElemCircumradiusBridgeProp` (`C18`): elementary surface-isoperimetry-free slice-adapted bridge using Theorem 1.3's golden-ratio area threshold `π R_max²`.

## 2. Statements (`LopezCMC/Paper/Statements.lean`)
Contains all 22 mapped declarations (`C01`–`C22`) corresponding to `CLAIM_MAP.tsv`, wired cleanly to the proof modules below.

## 3. Proofs (`LopezCMC/Proofs/`)

Built on Lean 4.35.0 and Mathlib `v4.35.0` (using Mathlib's real/complex analysis, interval integration, `ContDiff`, `ConvexOn`, and special-function libraries).

### Track A — Near-Disk Refutation, Jacobi DtN Spectrum, & Positive Kernel (`C01`–`C11`)
- `HemisphereAndAlgebra.lean`: `C01` (`hemisphere_is_cmc1_sol_proved`), `C10` (`lem_2_1_pointwise_gradient_proved`), `C11` (`thm_2_3_shifted_transversality_proved`).
- `JacobiDtN.lean`: `C09` (`lem_3_1_jacobi_eigenfuncs_proved`).
- `PositiveKernel.lean`: `C06` (`thm_1_2_positive_kernel_proved`, `eq:pos-kernel`), `C08` (`thm_1_2_fourier_cancel_proved`, `eq:fourier-cancel`), and `deltaCrit_cos_two`.
- `EllipseCore.lean`: `C02` (`thm_1_1_ellipse_core_proved`).
- `PoissonCore.lean`: `C04` (`thm_1_1_poisson_core_proved`).
- `NearDiskBridges.lean`: `C03` (`thm_1_1_ellipses_nonexistence_proved`), `C05` (`thm_1_1_poisson_nonexistence_proved`), `C07` (`thm_1_2_dichotomy_proved`).

### Track B — Golden-Ratio Coarea, Slice-Adapted Circumradius, & Barriers (`C12`–`C22`)
- `GoldenEnvelope.lean`: `C12` (`thm_1_3_golden_envelope`).
- `GoldenHeight.lean`: `C13` (`thm_1_3_golden_height_and_rmax`), `C14` (`thm_1_3_golden_existence`), `C20` (`sec_1_isoperimetric_chain`). Note: in `C13`, the superlevel area ODE inequality is stated with pointwise `DifferentiableAt ℝ a t` on `(0, M)` rather than almost everywhere, enabling a direct Mean Value Theorem proof of `M ≤ Ψ(R)`.
- `Circumradius.lean`: `C15` (`thm_1_4_circumradius_core`), `C16` (`thm_1_4_circumradius_existence`).
- `ElemCircumradius.lean`: `C17` (`app_c_elem_circumradius_core`), `C18` (`app_c_elem_circumradius_existence`).
- `BarriersAndBounds.lean`: `C19` (`lem_5_1_half_cylinder_pde`), `C21` (`sec_6_barbosa_lower_branch`), `C22` (`sec_7_width_necessity`).

## 4. Independent Verification & Kernel Checkers

All 22 mapped declarations (`LopezCMC.Paper.*`) and the 10 standalone unconditional Palomar targets (`LopezCMCRegistry.*`) are checked across:
- `scripts/check.sh` and `scripts/audit.py` (`AUDIT.md`), verifying `[propext, Classical.choice, Quot.sound]` only;
- `scripts/kernel_replay.sh`, replaying the full export across all 6 pre-submission export replay invocations (`leanchecker` standard and `leanchecker-paranoid`, both exercising Lean's default kernel, alongside `lean4lean`, bundled `nanoda`, `con-leche --verified`, and `con-ron --verified`), plus standalone **`nanoda 0.4.32`**;
- `lake comparator` (standard, `--paranoid`, external **`nanoda 0.4.32`**, and mutated-statement negative controls) against `comparator/Challenge.lean` (22 targets) and the standalone Palomar challenge (10 targets).
