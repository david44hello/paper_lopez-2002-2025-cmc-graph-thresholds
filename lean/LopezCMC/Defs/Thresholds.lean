module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

@[expose] public section

/-!
# Golden-Ratio Coarea Height and Slice-Adapted Circumradius Threshold Definitions

Definitions matching Sections 1, 5, 6, 7, and Appendix C of the paper:
- `uStar`, `phiCoarea`, `phiEnv`, `psiHeight`, `Rmax`: golden-ratio conjugate `u_* = (√5 - 1)/2`,
  coarea integrand `φ(u) = √(1 - u²)/u`, exact lower convex envelope `φ**(u)`, height bound `Ψ(R)`,
  and improved convex area threshold radius `R_max = 0.8527115397...` (Theorem 1.3).
- `etaCirc`, `cCirc`, `betaCirc`, `Lseg`, `Aseg`, `LsegAt`, `AsegAt`: circular-segment geometry
  for the slice-adapted circumradius threshold `R_crit = 0.87792173...` (Theorem 1.4) and
  surface-isoperimetry-free variant `R_crit,elem = 0.87693602...` (Appendix C).
- `halfCylCap`, `halfCylStrip`: horizontal circular half-cylinder barriers (Lemma 5.1(1)).
-/

namespace LopezCMC

/-! ### Golden-Ratio Coarea Height Bound (Theorem 1.3) -/

/-- Golden ratio conjugate `u_* = (√5 - 1) / 2` (unique positive root of `u_*² + u_* = 1`). -/
noncomputable def uStar : ℝ :=
  (Real.sqrt 5 - 1) / 2

/-- Coarea integrand `φ(u) = √(1 - u²) / u` on `(0, 1]`. -/
noncomputable def phiCoarea (u : ℝ) : ℝ :=
  Real.sqrt (1 - u ^ 2) / u

/-- Exact lower convex envelope `φ**(u)` of `φ` on `(0, 1]`:
equals `φ(u)` on `(0, u_*]` and the tangent line `u_*^{-5/2} (1 - u)` on `[u_*, 1]`. -/
noncomputable def phiEnv (u : ℝ) : ℝ :=
  if u ≤ uStar then phiCoarea u else uStar ^ (-(5 : ℝ) / 2) * (1 - u)

/-- Golden-ratio coarea height bound `Ψ(R)` for `R ∈ (0, 1)` (`eq:psi-height`). -/
noncomputable def psiHeight (R : ℝ) : ℝ :=
  if R ≤ uStar then
    1 - Real.sqrt (1 - R ^ 2)
  else
    1 - Real.sqrt uStar + uStar ^ ((5 : ℝ) / 2) * Real.log (uStar ^ 2 / (1 - R))

/-- Closed-form unique root `R_max = 0.8527115397...` of `Ψ(R_max) = 1/2` (Theorem 1.3(2)). -/
noncomputable def Rmax : ℝ :=
  1 - uStar ^ 2 * Real.exp (-((Real.sqrt uStar - (1 / 2 : ℝ)) / uStar ^ ((5 : ℝ) / 2)))

/-! ### Slice-Adapted Circumradius Thresholds (Theorem 1.4 & Appendix C) -/

/-- Vertical-slice half-width `η(s) = √(1 - (1/2 + √(1 - s²))²)` for `s ∈ [√3/2, 0.89]`. -/
noncomputable def etaCirc (s : ℝ) : ℝ :=
  Real.sqrt (1 - ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2)

/-- Supporting-line threshold offset `c(s) = 1/2 + η(s)`. -/
noncomputable def cCirc (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) + etaCirc s

/-- Circular-segment angle `β(s) = arccos(c(s) / s)`. -/
noncomputable def betaCirc (s : ℝ) : ℝ :=
  Real.arccos (cCirc s / s)

/-- Perimeter `L_seg(s) = 2 s (π - β(s) + sin β(s))` of the shaved disk
`B_s(0) ∩ {x > -c(s)}` (Theorem 1.4). -/
noncomputable def Lseg (s : ℝ) : ℝ :=
  2 * s * (Real.pi - betaCirc s + Real.sin (betaCirc s))

/-- Area `A_seg(s) = s² (π - β(s) + sin β(s) cos β(s))` of the shaved disk
`B_s(0) ∩ {x > -c(s)}` (Appendix C). -/
noncomputable def Aseg (s : ℝ) : ℝ :=
  s ^ 2 * (Real.pi - betaCirc s + Real.sin (betaCirc s) * Real.cos (betaCirc s))

/-- Perimeter `L(B_s(0) ∩ {x > x_p})` as a function of supporting-line coordinate `x_p ∈ [-s, 0]`. -/
noncomputable def LsegAt (s xp : ℝ) : ℝ :=
  2 * s * (Real.pi - Real.arccos (-xp / s) + Real.sin (Real.arccos (-xp / s)))

/-- Area `|B_s(0) ∩ {x > x_p}|` as a function of supporting-line coordinate `x_p ∈ [-s, 0]`. -/
noncomputable def AsegAt (s xp : ℝ) : ℝ :=
  s ^ 2 * (Real.pi - Real.arccos (-xp / s) +
    Real.sin (Real.arccos (-xp / s)) * Real.cos (Real.arccos (-xp / s)))

/-- Extended `η` vanishing for `s ≤ √3/2` (used uniformly across `t R ∈ (0, R]`). -/
noncomputable def etaCircExt (s : ℝ) : ℝ :=
  if s ≤ Real.sqrt 3 / 2 then 0 else etaCirc s

/-! ### Half-Cylinder Barriers (Lemma 5.1(1)) -/

/-- Horizontal half-cylinder barrier cap `ψ(x) = √(1/4 - (x - x₀)²) - √(1/4 - x₀²)`
on `[0, x₀]` (`x₀ ∈ (0, 1/2)`). -/
noncomputable def halfCylCap (x₀ x : ℝ) : ℝ :=
  Real.sqrt ((1 / 4 : ℝ) - (x - x₀) ^ 2) - Real.sqrt ((1 / 4 : ℝ) - x₀ ^ 2)

end LopezCMC
