# Audit Notes (`LopezCMCLean`)

This note documents the exact scope, boundary between unconditional results and explicit classical PDE/isoperimetry hypotheses, and verification hygiene of `LopezCMCLean` (`lean/LopezCMC/Paper/Statements.lean`, matching `v1.03`, TeX `md5: b1bb7e834bcd06fa15ad06fba675f474`).

## 1. Zero Custom Foundations

Every declaration in `LopezCMC/Paper/Statements.lean` (all 22 mapped rows of `CLAIM_MAP.tsv`) compiles in Lean 4.35.0 `module` mode with `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, and depends strictly on Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`), as audited in `AUDIT.md`.

## 2. Unconditional Core vs. Explicit Classical PDE / Isoperimetry Bridges

- **16 unconditional declarations** (`C01`, `C02`, `C04`, `C06`, `C08`–`C13`, `C15`, `C17`, `C19`–`C22`): proved completely from Mathlib alone, including the unit-hemisphere classical CMC-1 non-vacuity proof (`C01`), exact ellipse area and 4th-order perimeter/flux asymptotics (`C02`), real-analytic strictly convex Poisson-kernel family geometry/convexity/Fourier-Parseval/flux-energy cancellation/DtN overhang (`C04`), exact positive-kernel identity `eq:pos-kernel` and universal instability `δ_crit(f) > 0` (`C06`), exact Fourier cancellation (`C08`), hemisphere Jacobi eigenfunctions and DtN spectrum (`C09`), pointwise gradient & shifted-origin transversality bounds (`C10`, `C11`), golden-ratio lower convex envelope `φ**`, coarea ODE height bound `M ≤ Ψ(R)`, and 8-digit certified `R_max` (`C12`, `C13`), slice-adapted circumradius thresholds `R_crit > √3/2` and `R_crit,elem > √3/2` with uniform inward-slice cap ceiling (`C15`, `C17`), horizontal half-cylinder barrier PDE (`C19`), strict isoperimetric chain & Bieberbach corollary (`C20`), Barbosa--do Carmo lower-branch area bound (`C21`), and rectangular minimal-width necessity (`C22`).
- **6 bridge-conditional declarations (`PROVED-GIVEN`)** (`C03`, `C05`, `C07`, `C14`, `C16`, `C18`): the paper's full PDE existence/non-existence conclusions depend on classical 2D elliptic PDE regularity (Gilbarg--Trudinger 2001 Thms. 6.6, 6.14, 9.31, 12.4, 13.8; Krylov--Nirenberg--Schauder bootstrap; Lyapunov--Schmidt degree-1 covering; Sard--coarea exhaustion; Barbosa--do Carmo 1978 surface isoperimetry). Rather than asserting custom Lean declarations, each bridge is stated explicitly as a named `Prop` hypothesis in `LopezCMC/Defs/ExternalInputs.lean` and passed explicitly as an argument to the corresponding theorem in `LopezCMC/Paper/Statements.lean`.
- **1 unmapped open conjecture (`NC01`)**: Conjecture 7.1 (`conj:sharp-infima`, extremal convex detachment configurations — flat boundary segment for `c_area^*`, `c_perim^*`, `c_diam^*`, `c_circ^*`, with circular-segment extremizers for area and circumradius) is an open conjecture in the paper and is explicitly excluded from the proved count in `CLAIM_MAP.tsv`.

## 3. Pre-Proof Freeze, Scope Boundaries, & Comparator Integrity

`LopezCMC/Defs/{NearDisk,Thresholds,ExternalInputs}.lean`, `LopezCMC/Paper/Statements.lean`, and `CLAIM_MAP.tsv` were frozen and independently audited before proof development. `comparator/Challenge.lean` preserves the frozen pre-proof statement file verbatim, so `lake comparator` certifies exact definitional type equality for all 22 declarations.

Transparent scope boundaries relative to the printed paper:
- `HasClassicalCMC1` encodes classical `C²(Ω) ∩ C⁰(closure Ω)` solvability without separately formalizing uniqueness or boundary regularity upgrades (`C^{2,γ}` / `C^∞ ∩ Lip`) in `C07`, `C14`, `C16`, `C18`.
- `C13` (`thm_1_3_golden_height_and_rmax`) states the superlevel area ODE hypothesis pointwise (`DifferentiableAt ℝ a t` on `(0, M)`) rather than almost everywhere for a direct Mean Value Theorem proof.
- `C04` proves strict convexity `0 < polarCurvature (poissonRadius α) θ` without recording the explicit `1 + O(α^{1/2})` rate in the statement type; Remark 3.2 and Appendix B.2 (numerical verification notes) are not formalized as standalone theorems.
- Two minor pre-proof docstring wording slips in `Statements.lean` (lines 103 & 273: `R_circ ≤ 1 - (1/2) α^{9/2}` and `< 1/2 - δ₂²/2`) do not affect any formal type or `RegistryChallenge.lean` (where exact bounds `pairwise distance < 2 - α^{9/2}` and `≤ 1/2 - δ₂²/2` are stated verbatim).
