module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-!
# Standalone Challenge: Unconditional Core Theorems on López's (2002/2025) CMC Graph Threshold Problem

Standalone Mathlib-only challenge file defining the normalized CMC-1 Dirichlet problem on planar
domains, polar domains and boundary curvature, the explicit ellipse (`E_ε`) and real-analytic
Poisson-kernel (`Ω_α`) counterexample families, the hemisphere Jacobi Dirichlet-to-Neumann
Fourier multiplier (`𝒟_L`, acting on the mean-zero part of its input), positive kernel `(π - τ) sin τ`, golden-ratio lower convex envelope (`φ**`) and
coarea height bound (`Ψ`, `R_max`), slice-adapted circumradius functionals (`L_seg`, `A_seg`),
and horizontal half-cylinder barrier (`halfCylCap`), together with the ten flagship unconditional
theorems of the paper:
1. `hemisphere_is_cmc1_sol` (unit hemisphere non-vacuity check),
2. `thm_1_1_ellipse_core` (Theorem 1.1(1) ellipse refutation geometry, flux, and overhang),
3. `thm_1_1_poisson_core` (Theorem 1.1(2) real-analytic strictly convex Poisson-kernel family),
4. `thm_1_2_positive_kernel` (Theorem 1.2(1) exact positive-kernel identity & `δ_crit(f) > 0`),
5. `lem_3_1_jacobi_eigenfuncs` (Lemma 3.1(1) exact hemisphere Jacobi eigenfunctions & DtN spectrum),
6. `thm_1_3_golden_envelope` (Theorem 1.3 golden-ratio lower convex envelope `φ**`),
7. `thm_1_3_golden_height_and_rmax` (Theorem 1.3 coarea height ODE bound & 8-digit `R_max`),
8. `thm_1_4_circumradius_core` (Theorem 1.4 slice-adapted circumradius `R_crit > √3/2`),
9. `app_c_elem_circumradius_core` (Appendix C elementary circumradius `R_crit,elem > √3/2`),
10. `lem_5_1_half_cylinder_pde` (Lemma 5.1(1) explicit horizontal half-cylinder barrier PDE).
-/

namespace LopezCMCRegistry

open scoped ContDiff

/-! ### Part 1: Classical Normalized CMC-1 Dirichlet Problem (`H = 1`) -/

/-- The unit disk `B_1 = {x ∈ ℝ² : |x| < 1}`. -/
def unitDisk : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}

/-- The upper unit hemisphere graph `v₀(x, y) = √(1 - x² - y²)`. -/
noncomputable def hemisphereGraph (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)

/-- Partial-derivative gradient `Dv(x, y) = (∂₁v, ∂₂v)` of `v : ℝ × ℝ → ℝ`. -/
noncomputable def grad2D (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun t => v (t, p.2)) p.1, deriv (fun t => v (p.1, t)) p.2)

/-- Mean-curvature flux vector `T(p) = p / √(1 + |p|²)` on `ℝ²`. -/
noncomputable def cmcFlux (g : ℝ × ℝ) : ℝ × ℝ :=
  (g.1 / Real.sqrt (1 + g.1 ^ 2 + g.2 ^ 2), g.2 / Real.sqrt (1 + g.1 ^ 2 + g.2 ^ 2))

/-- Mean-curvature divergence operator `div(Dv / √(1 + |Dv|²))` at `p ∈ ℝ²`. -/
noncomputable def cmcDiv (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t => (cmcFlux (grad2D v (t, p.2))).1) p.1 +
    deriv (fun t => (cmcFlux (grad2D v (p.1, t))).2) p.2

/-- A classical `C²(Ω) ∩ C⁰(closure Ω)` solution of the normalized CMC-1 Dirichlet problem. -/
def IsClassicalCMC1Sol (Ω : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧
  ContinuousOn v (closure Ω) ∧
  (∀ x ∈ frontier Ω, v x = 0) ∧
  (∀ x ∈ Ω, cmcDiv v x = -2)

/-- Existence of a classical CMC-1 Dirichlet solution on `Ω`. -/
def HasClassicalCMC1 (Ω : Set (ℝ × ℝ)) : Prop :=
  ∃ v : ℝ × ℝ → ℝ, IsClassicalCMC1Sol Ω v

/-! ### Part 2: Polar Domain Geometry, Counterexample Families, & Jacobi DtN Operator -/

/-- Planar domain bounded by polar radius `r : ℝ → ℝ`. -/
def polarDomain (r : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ (ρ θ : ℝ), 0 ≤ ρ ∧ ρ < r θ ∧ p = (ρ * Real.cos θ, ρ * Real.sin θ)}

/-- Area of a polar domain: `|Ω(r)| = (1/2) ∫₀^{2π} r(θ)² dθ`. -/
noncomputable def polarArea (r : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (r θ) ^ 2

/-- Perimeter of a polar domain: `L(Ω(r)) = ∫₀^{2π} √(r(θ)² + r'(θ)²) dθ`. -/
noncomputable def polarPerim (r : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt ((r θ) ^ 2 + (deriv r θ) ^ 2)

/-- Signed boundary curvature of a polar curve `r(θ)`. -/
noncomputable def polarCurvature (r : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ((r θ) ^ 2 + 2 * (deriv r θ) ^ 2 - r θ * deriv (deriv r) θ) /
    ((r θ) ^ 2 + (deriv r θ) ^ 2) ^ ((3 : ℝ) / 2)

/-- Squared Euclidean distance between two points of `ℝ²`. -/
def distSq2D (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Polar radius of the near-circular ellipse `E_ε` (Theorem 1.1(1)). -/
noncomputable def ellipseRadius (ε θ : ℝ) : ℝ :=
  1 / Real.sqrt ((Real.cos θ) ^ 2 / (1 + ε) ^ 2 + (Real.sin θ) ^ 2 / (1 - ε) ^ 2)

/-- Periodic Poisson kernel `P_q(θ) = (1 - q²) / (1 - 2 q cos θ + q²)`. -/
noncomputable def poissonKernel (q θ : ℝ) : ℝ :=
  (1 - q ^ 2) / (1 - 2 * q * Real.cos θ + q ^ 2)

/-- Polar radius of the real-analytic strictly convex domain `Ω_α` (Theorem 1.1(2)). -/
noncomputable def poissonRadius (α θ : ℝ) : ℝ :=
  1 - α ^ ((7 : ℝ) / 2) * poissonKernel (1 - α) θ

/-- `m`-th real cosine Fourier coefficient `a_m = (1/π) ∫₀^{2π} f(θ) cos(m θ) dθ`. -/
noncomputable def fourierCos (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.cos ((m : ℝ) * θ)

/-- `m`-th real sine Fourier coefficient `b_m = (1/π) ∫₀^{2π} f(θ) sin(m θ) dθ`. -/
noncomputable def fourierSin (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.sin ((m : ℝ) * θ)

/-- Hemisphere Jacobi Dirichlet-to-Neumann Fourier multiplier `𝒟_L` acting on the mean-zero part of
its input (summing modes `m ≥ 1`, which removes any nonzero constant mode; Green's identity for the
homogeneous hemisphere Jacobi equation requires mean-zero boundary data because the zero-boundary
Jacobi field `cos φ` has constant nonzero normal derivative at the equator). -/
noncomputable def dtnOp (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑' m : ℕ,
    ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
      (fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
       fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ))

/-- Minimum overhang magnitude `μ_-(f) = -min_{θ ∈ [0, 2π]} (𝒟_L f)(θ)`. -/
noncomputable def muMinus (f : ℝ → ℝ) : ℝ :=
  -(sInf (Set.image (dtnOp f) (Set.Icc 0 (2 * Real.pi))))

/-- Area-deficit Fourier quadratic form `Λ_area(f)`. -/
noncomputable def lambdaArea (f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' m : ℕ,
    ((((m + 2 : ℕ) : ℝ) ^ 2 - 1) / ((m + 2 : ℕ) : ℝ) ^ 2) *
      ((fourierCos f (m + 2)) ^ 2 + (fourierSin f (m + 2)) ^ 2)

/-- Critical second-order area deficit `δ_crit(f) = μ_-(f)² - Λ_area(f)`. -/
noncomputable def deltaCrit (f : ℝ → ℝ) : ℝ :=
  (muMinus f) ^ 2 - lambdaArea f

/-- Positive integral kernel `(π - τ) sin τ` in Theorem 1.2(1). -/
noncomputable def posKernel (τ : ℝ) : ℝ :=
  (Real.pi - τ) * Real.sin τ

/-- Radial stereographic profile `u_m(t)` (normalized by `u_m(1) = 1`) for the `m`-th hemisphere
Jacobi eigenfunction. -/
noncomputable def jacobiRadial (m : ℕ) (t : ℝ) : ℝ :=
  (1 / (m : ℝ)) * t ^ m * ((((m : ℝ) + 1) + ((m : ℝ) - 1) * t ^ 2) / (1 + t ^ 2))

/-- `m`-th hemisphere Jacobi eigenfunction `ψ_m(φ, θ) = jacobiRadial m (tan(φ/2)) cos(m θ)`. -/
noncomputable def jacobiEigenfunc (m : ℕ) (φ θ : ℝ) : ℝ :=
  jacobiRadial m (Real.tan (φ / 2)) * Real.cos ((m : ℝ) * θ)

/-! ### Part 3: Golden-Ratio Coarea, Slice-Adapted Circumradius, & Half-Cylinder Thresholds -/

/-- Golden ratio conjugate `u_* = (√5 - 1) / 2`. -/
noncomputable def uStar : ℝ :=
  (Real.sqrt 5 - 1) / 2

/-- Coarea integrand `φ(u) = √(1 - u²) / u` on `(0, 1]`. -/
noncomputable def phiCoarea (u : ℝ) : ℝ :=
  Real.sqrt (1 - u ^ 2) / u

/-- Exact lower convex envelope `φ**(u)` of `φ` on `(0, 1]`. -/
noncomputable def phiEnv (u : ℝ) : ℝ :=
  if u ≤ uStar then phiCoarea u else uStar ^ (-(5 : ℝ) / 2) * (1 - u)

/-- Golden-ratio coarea height bound `Ψ(R)` for `R ∈ (0, 1)`. -/
noncomputable def psiHeight (R : ℝ) : ℝ :=
  if R ≤ uStar then
    1 - Real.sqrt (1 - R ^ 2)
  else
    1 - Real.sqrt uStar + uStar ^ ((5 : ℝ) / 2) * Real.log (uStar ^ 2 / (1 - R))

/-- Closed-form unique root `R_max = 0.8527115397...` of `Ψ(R_max) = 1/2`. -/
noncomputable def Rmax : ℝ :=
  1 - uStar ^ 2 * Real.exp (-((Real.sqrt uStar - (1 / 2 : ℝ)) / uStar ^ ((5 : ℝ) / 2)))

/-- Vertical-slice half-width `η(s) = √(1 - (1/2 + √(1 - s²))²)`. -/
noncomputable def etaCirc (s : ℝ) : ℝ :=
  Real.sqrt (1 - ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2)

/-- Supporting-line threshold offset `c(s) = 1/2 + η(s)`. -/
noncomputable def cCirc (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) + etaCirc s

/-- Circular-segment angle `β(s) = arccos(c(s) / s)`. -/
noncomputable def betaCirc (s : ℝ) : ℝ :=
  Real.arccos (cCirc s / s)

/-- Perimeter `L_seg(s)` of the shaved disk `B_s(0) ∩ {x > -c(s)}` (Theorem 1.4). -/
noncomputable def Lseg (s : ℝ) : ℝ :=
  2 * s * (Real.pi - betaCirc s + Real.sin (betaCirc s))

/-- Area `A_seg(s)` of the shaved disk `B_s(0) ∩ {x > -c(s)}` (Appendix C). -/
noncomputable def Aseg (s : ℝ) : ℝ :=
  s ^ 2 * (Real.pi - betaCirc s + Real.sin (betaCirc s) * Real.cos (betaCirc s))

/-- Perimeter `L(B_s(0) ∩ {x > x_p})` as a function of supporting-line coordinate `x_p ∈ [-s, 0]`. -/
noncomputable def LsegAt (s xp : ℝ) : ℝ :=
  2 * s * (Real.pi - Real.arccos (-xp / s) + Real.sin (Real.arccos (-xp / s)))

/-- Area `|B_s(0) ∩ {x > x_p}|` as a function of supporting-line coordinate `x_p ∈ [-s, 0]`. -/
noncomputable def AsegAt (s xp : ℝ) : ℝ :=
  s ^ 2 * (Real.pi - Real.arccos (-xp / s) +
    Real.sin (Real.arccos (-xp / s)) * Real.cos (Real.arccos (-xp / s)))

/-- Extended `η` vanishing for `s ≤ √3/2`. -/
noncomputable def etaCircExt (s : ℝ) : ℝ :=
  if s ≤ Real.sqrt 3 / 2 then 0 else etaCirc s

/-- Horizontal half-cylinder barrier cap `ψ(x) = √(1/4 - (x - x₀)²) - √(1/4 - x₀²)`. -/
noncomputable def halfCylCap (x₀ x : ℝ) : ℝ :=
  Real.sqrt ((1 / 4 : ℝ) - (x - x₀) ^ 2) - Real.sqrt ((1 / 4 : ℝ) - x₀ ^ 2)

/-! ### Part 4: The Ten Flagship Unconditional Theorems -/

/-- Non-vacuity check: the upper unit hemisphere is a classical CMC-1 solution on `B_1`. -/
theorem hemisphere_is_cmc1_sol :
    IsClassicalCMC1Sol unitDisk hemisphereGraph ∧ HasClassicalCMC1 unitDisk := by
  sorry

/-- Theorem 1.1(1) core: exact ellipse area, 4th-order perimeter/flux asymptotics, and overhang constants. -/
theorem thm_1_1_ellipse_core :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      polarArea (ellipseRadius ε) = Real.pi * (1 - ε ^ 2) ∧
      polarArea (ellipseRadius ε) < Real.pi) ∧
    (∃ ε₀ > 0, ∃ C > 0, ε₀ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      |polarPerim (ellipseRadius ε) - 2 * Real.pi * (1 + ε ^ 2 / 4)| ≤ C * ε ^ 4 ∧
      |(polarPerim (ellipseRadius ε) - 2 * polarArea (ellipseRadius ε)) -
          (5 / 2 : ℝ) * Real.pi * ε ^ 2| ≤ C * ε ^ 4) ∧
    deltaCrit (fun θ => Real.cos (2 * θ)) = (15 : ℝ) / 8 ∧
    Real.sqrt ((11 : ℝ) / 8) - (3 / 2 : ℝ) < 0 := by
  sorry

/-- Theorem 1.1(2) core: real-analytic strictly convex Poisson-kernel family `Ω_α` (establishing
positive curvature `κ > 0`, without the paper's `1 + O(α^{1/2})` rate; the boundary overhang
`dtnOp (poissonRadius α) 0` and Dirichlet energy `(1/2) ∫ (dtnOp (poissonRadius α))²` are computed
from the mean-zero projection of `r_α`, removing its nonzero mean `1 - α^{7/2}`). -/
theorem thm_1_1_poisson_core :
    ∃ α₀ > 0, ∃ C > 0, α₀ < (1 / 10 : ℝ) ∧ ∀ α : ℝ, 0 < α → α < α₀ →
      ContDiff ℝ ω (poissonRadius α) ∧
      (∀ θ : ℝ, 0 < poissonRadius α θ ∧ poissonRadius α θ ≤ 1 - (1 / 2 : ℝ) * α ^ ((9 : ℝ) / 2)) ∧
      (∀ p ∈ polarDomain (poissonRadius α), ∀ q ∈ polarDomain (poissonRadius α),
        distSq2D p q < (2 - α ^ ((9 : ℝ) / 2)) ^ 2) ∧
      (∀ θ : ℝ, 0 < polarCurvature (poissonRadius α) θ) ∧
      polarArea (poissonRadius α) < Real.pi ∧
      |polarArea (poissonRadius α) - (Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2))| ≤ C * α ^ 6 ∧
      polarPerim (poissonRadius α) < 2 * Real.pi ∧
      |polarPerim (poissonRadius α) -
        (2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4)| ≤ C * α ^ 5 ∧
      |(polarPerim (poissonRadius α) - 2 * polarArea (poissonRadius α)) -
        (2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4)| ≤ C * α ^ 5 ∧
      |(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (dtnOp (poissonRadius α) θ) ^ 2) -
        (Real.pi / 2) * α ^ 4| ≤ C * α ^ 5 ∧
      dtnOp (poissonRadius α) 0 =
        -2 * α ^ ((7 : ℝ) / 2) * ((1 - α) / α ^ 2 - Real.log (1 / α)) ∧
      Real.sqrt 2 * α ^ ((7 : ℝ) / 4) - 2 * α ^ ((3 : ℝ) / 2) < 0 := by
  sorry

/-- Theorem 1.2(1): exact positive-kernel identity and universal first-order instability `δ_crit(f) > 0`. -/
theorem thm_1_2_positive_kernel (f : ℝ → ℝ)
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_mean : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0)
    (hf_mode : ∃ m : ℕ, 2 ≤ m ∧ (fourierCos f m ≠ 0 ∨ fourierSin f m ≠ 0)) :
    0 < muMinus f ∧
    (∀ θ : ℝ, 0 ≤ dtnOp f θ + muMinus f) ∧
    deltaCrit f =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ τ in (0 : ℝ)..(2 * Real.pi),
            posKernel τ * (dtnOp f θ + muMinus f) * (dtnOp f (θ - τ) + muMinus f) ∧
    0 < deltaCrit f := by
  sorry

/-- Lemma 3.1(1): exact hemisphere Jacobi eigenfunctions and DtN spectrum `(m² - 1)/m`. -/
theorem lem_3_1_jacobi_eigenfuncs (m : ℕ) (hm : 1 ≤ m) :
    (∀ t : ℝ, 0 < t → t < 1 →
      ((1 + t ^ 2) ^ 2 / 4) *
        (deriv (deriv (jacobiRadial m)) t + deriv (jacobiRadial m) t / t -
          ((m : ℝ) ^ 2 / t ^ 2) * jacobiRadial m t) +
      2 * jacobiRadial m t = 0) ∧
    jacobiRadial m 1 = 1 ∧
    HasDerivAt (jacobiRadial m) ((((m : ℝ) ^ 2 - 1) / (m : ℝ))) 1 ∧
    (∀ φ : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), jacobiEigenfunc m φ θ * Real.cos φ = 0) := by
  sorry

/-- Theorem 1.3 (Steps 2--3): golden-ratio lower convex envelope `φ**` and perimeter-monotonicity. -/
theorem thm_1_3_golden_envelope :
    uStar ^ 2 + uStar = 1 ∧
    0 < uStar ∧ uStar < Real.sqrt ((2 : ℝ) / 3) ∧ uStar < 1 ∧
    ContDiffOn ℝ 1 phiEnv (Set.Ioo 0 1) ∧
    ContinuousOn phiEnv (Set.Ioc 0 1) ∧
    ConvexOn ℝ (Set.Ioc 0 1) phiEnv ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) 1, phiEnv u ≤ phiCoarea u) ∧
    (∀ a : ℝ, 0 < a → StrictMonoOn (fun p => p * phiEnv (2 * a / p)) (Set.Ioi (2 * a))) := by
  sorry

/-- Theorem 1.3 (Steps 3--4): coarea ODE height bound `M ≤ Ψ(R)` and 8-digit certified `R_max`. -/
theorem thm_1_3_golden_height_and_rmax :
    (∀ R ∈ Set.Ioo (0 : ℝ) 1,
      ∫ r in (0 : ℝ)..R, (phiEnv r)⁻¹ = psiHeight R) ∧
    (∀ (R M : ℝ) (a : ℝ → ℝ),
      0 < R → R < 1 → 0 < M →
      ContinuousOn a (Set.Icc 0 M) →
      AntitoneOn a (Set.Icc 0 M) →
      a 0 = Real.pi * R ^ 2 → a M = 0 →
      (∀ t ∈ Set.Ico 0 M, 0 < a t) →
      (∀ t ∈ Set.Ioo 0 M,
        DifferentiableAt ℝ a t ∧
        2 * Real.sqrt (Real.pi * a t) * phiEnv (Real.sqrt (a t / Real.pi)) ≤ -(deriv a t)) →
      M ≤ psiHeight R) ∧
    StrictMonoOn psiHeight (Set.Ioo 0 1) ∧
    (0 < Rmax ∧ Rmax < 1 ∧ psiHeight Rmax = (1 / 2 : ℝ)) ∧
    (∀ R ∈ Set.Ioo (0 : ℝ) 1, psiHeight R = (1 / 2 : ℝ) → R = Rmax) ∧
    ((85271153 : ℝ) / 100000000 < Rmax ∧ Rmax < (85271154 : ℝ) / 100000000) ∧
    ((72711697 : ℝ) / 100000000 < Rmax ^ 2 ∧ Rmax ^ 2 < (72711698 : ℝ) / 100000000) := by
  sorry

/-- Theorem 1.4 core: slice-adapted circumradius `R_crit = 0.87792173... > √3/2` and uniform ceiling. -/
theorem thm_1_4_circumradius_core :
    (∀ s ∈ Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100),
      0 ≤ etaCirc s ∧ etaCirc s < (3 : ℝ) / 10 ∧ cCirc s < (4 : ℝ) / 5 ∧ cCirc s < s) ∧
    StrictMonoOn Lseg (Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100)) ∧
    (∃! R_crit : ℝ, R_crit ∈ Set.Ioo (Real.sqrt 3 / 2) ((89 : ℝ) / 100) ∧
      Lseg R_crit = Real.sqrt 3 * Real.pi) ∧
    (∀ R_crit ∈ Set.Ioo (Real.sqrt 3 / 2) ((89 : ℝ) / 100),
      Lseg R_crit = Real.sqrt 3 * Real.pi →
      Real.sqrt 3 / 2 < R_crit ∧
      (87792173 : ℝ) / 100000000 < R_crit ∧ R_crit < (87792174 : ℝ) / 100000000) ∧
    (∀ s : ℝ, 0 < s → ∀ xp ∈ Set.Ioo (-s) 0,
      HasDerivAt (LsegAt s) (-2 * Real.tan (Real.arccos (-xp / s) / 2)) xp ∧
      -2 ≤ -2 * Real.tan (Real.arccos (-xp / s) / 2) ∧
      -2 * Real.tan (Real.arccos (-xp / s) / 2) ≤ 0) ∧
    (∀ (R δ₂ : ℝ), 0 < R → R < (89 : ℝ) / 100 → 0 < δ₂ → δ₂ < (1 / 2 : ℝ) →
      ∀ s ∈ Set.Ioc 0 R,
        etaCircExt s + δ₂ ≤ 1 ∧
        Real.sqrt (1 - (etaCircExt s + δ₂) ^ 2) - Real.sqrt (1 - s ^ 2) ≤
          (1 / 2 : ℝ) - (1 / 2 : ℝ) * δ₂ ^ 2) := by
  sorry

/-- Appendix C core: elementary circumradius threshold `R_crit,elem = 0.87693602... > √3/2`. -/
theorem app_c_elem_circumradius_core :
    StrictMonoOn Aseg (Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100)) ∧
    (∃! R_elem : ℝ, R_elem ∈ Set.Ioo (Real.sqrt 3 / 2) ((89 : ℝ) / 100) ∧
      Aseg R_elem = Real.pi * Rmax ^ 2) ∧
    (∀ R_elem ∈ Set.Ioo (Real.sqrt 3 / 2) ((89 : ℝ) / 100),
      Aseg R_elem = Real.pi * Rmax ^ 2 →
      Real.sqrt 3 / 2 < R_elem ∧
      (87693602 : ℝ) / 100000000 < R_elem ∧ R_elem < (87693603 : ℝ) / 100000000) ∧
    (∀ s : ℝ, 0 < s → ∀ xp ∈ Set.Ioo (-s) 0,
      HasDerivAt (AsegAt s) (-2 * Real.sqrt (s ^ 2 - xp ^ 2)) xp ∧
      -2 * s ≤ -2 * Real.sqrt (s ^ 2 - xp ^ 2) ∧
      -2 * Real.sqrt (s ^ 2 - xp ^ 2) ≤ 0) := by
  sorry

/-- Lemma 5.1(1): explicit horizontal half-cylinder barrier PDE and boundary slope. -/
theorem lem_5_1_half_cylinder_pde :
    (∀ x₀ : ℝ, 0 < x₀ → x₀ < (1 / 2 : ℝ) →
      halfCylCap x₀ 0 = 0 ∧
      halfCylCap x₀ x₀ = (1 / 2 : ℝ) - Real.sqrt ((1 / 4 : ℝ) - x₀ ^ 2) ∧
      HasDerivAt (halfCylCap x₀) (x₀ / Real.sqrt ((1 / 4 : ℝ) - x₀ ^ 2)) 0 ∧
      ∀ x ∈ Set.Ioo 0 x₀,
        deriv (fun t => deriv (halfCylCap x₀) t /
          Real.sqrt (1 + (deriv (halfCylCap x₀) t) ^ 2)) x = -2) ∧
    (∀ Mstar : ℝ, 0 < Mstar → Mstar < (1 / 2 : ℝ) →
      let x₀ := Real.sqrt (Mstar * (1 - Mstar))
      0 < x₀ ∧ x₀ < (1 / 2 : ℝ) ∧
      halfCylCap x₀ x₀ = Mstar ∧
      x₀ / Real.sqrt ((1 / 4 : ℝ) - x₀ ^ 2) =
        Real.sqrt (Mstar * (1 - Mstar)) / ((1 / 2 : ℝ) - Mstar)) := by
  sorry

end LopezCMCRegistry
