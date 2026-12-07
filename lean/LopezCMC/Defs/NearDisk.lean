module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-!
# Near-Disk Polar Domains, Fourier DtN Operator, and Hemisphere Jacobi Definitions

Definitions matching Sections 1--4 of the paper:
- `polarDomain`, `polarArea`, `polarPerim`, `polarCurvature`: planar polar domains,
  area `|Ω|`, perimeter `L(Ω)`, and signed boundary curvature `κ(θ)`.
- `ellipseDomain`, `ellipseRadius`: the near-circular ellipse family `E_ε` (Theorem 1.1(1)).
- `poissonKernel`, `poissonRadius`: the periodic Poisson kernel `P_q(θ)` and real-analytic
  domain boundary `r_α(θ) = 1 - α^{7/2} P_{1-α}(θ)` (Theorem 1.1(2)).
- `fourierCos`, `fourierSin`, `dtnOp`, `muMinus`, `lambdaArea`, `deltaCrit`, `posKernel`:
  Fourier coefficients, hemisphere Jacobi Dirichlet-to-Neumann operator `𝒟_L`,
  `μ_-(f)`, `Λ_area(f)`, `δ_crit(f)`, and the positive kernel `(π - τ) sin τ` (Theorem 1.2).
- `jacobiRadial`, `jacobiEigenfunc`: exact hemisphere Jacobi eigenfunctions `ψ_m(φ, θ)`
  (Lemma 3.1(1)).
- `IsClassicalCMC1Sol`, `HasClassicalCMC1`: classical `C²(Ω) ∩ C⁰(closure Ω)` solutions
  of the normalized CMC-1 Dirichlet problem `div(Dv / √(1 + |Dv|²)) = -2`, `v|_{\partial Ω} = 0`.
-/

namespace LopezCMC

/-! ### Classical Normalized CMC-1 Dirichlet Problem (`H = 1`) -/

/-- The unit disk `B_1 = {x ∈ ℝ² : |x| < 1}`. -/
def unitDisk : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}

/-- The open disk `B_R(0) = {x ∈ ℝ² : |x| < R}`. -/
def diskR (R : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}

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

/-- A function `v : ℝ × ℝ → ℝ` is a classical solution of the normalized CMC-1
Dirichlet problem (`eq:cmc-norm`): `div(Dv / √(1 + |Dv|²)) = -2` in `Ω`,
`v = 0` on `∂Ω`, `v ∈ C²(Ω) ∩ C⁰(closure Ω)`. -/
def IsClassicalCMC1Sol (Ω : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧
  ContinuousOn v (closure Ω) ∧
  (∀ x ∈ frontier Ω, v x = 0) ∧
  (∀ x ∈ Ω, cmcDiv v x = -2)

/-- Existence of a classical solution `v ∈ C²(Ω) ∩ C⁰(closure Ω)` of the normalized
CMC-1 Dirichlet problem on `Ω`. -/
def HasClassicalCMC1 (Ω : Set (ℝ × ℝ)) : Prop :=
  ∃ v : ℝ × ℝ → ℝ, IsClassicalCMC1Sol Ω v

/-! ### Polar Domain Geometry -/

/-- Planar domain bounded by polar radius `r : ℝ → ℝ`:
`Ω(r) = {(ρ cos θ, ρ sin θ) : 0 ≤ ρ < r(θ)}`. -/
def polarDomain (r : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ (ρ θ : ℝ), 0 ≤ ρ ∧ ρ < r θ ∧ p = (ρ * Real.cos θ, ρ * Real.sin θ)}

/-- Area of a polar domain: `|Ω(r)| = (1/2) ∫₀^{2π} r(θ)² dθ`. -/
noncomputable def polarArea (r : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (r θ) ^ 2

/-- Perimeter of a polar domain: `L(Ω(r)) = ∫₀^{2π} √(r(θ)² + r'(θ)²) dθ`. -/
noncomputable def polarPerim (r : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt ((r θ) ^ 2 + (deriv r θ) ^ 2)

/-- Signed boundary curvature of a polar curve `r(θ)`:
`κ(θ) = (r² + 2 (r')² - r r'') / (r² + (r')²)^{3/2}`. -/
noncomputable def polarCurvature (r : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ((r θ) ^ 2 + 2 * (deriv r θ) ^ 2 - r θ * deriv (deriv r) θ) /
    ((r θ) ^ 2 + (deriv r θ) ^ 2) ^ ((3 : ℝ) / 2)

/-- Squared Euclidean distance between two points of `ℝ²`. -/
def distSq2D (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-! ### Explicit Counterexample Families (Theorem 1.1) -/

/-- The near-circular ellipse `E_ε = {(x, y) : x²/(1+ε)² + y²/(1-ε)² < 1}` (Theorem 1.1(1)). -/
def ellipseDomain (ε : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 / (1 + ε) ^ 2 + p.2 ^ 2 / (1 - ε) ^ 2 < 1}

/-- Polar radius of the ellipse `E_ε`. -/
noncomputable def ellipseRadius (ε θ : ℝ) : ℝ :=
  1 / Real.sqrt ((Real.cos θ) ^ 2 / (1 + ε) ^ 2 + (Real.sin θ) ^ 2 / (1 - ε) ^ 2)

/-- Periodic Poisson kernel `P_q(θ) = (1 - q²) / (1 - 2 q cos θ + q²)`. -/
noncomputable def poissonKernel (q θ : ℝ) : ℝ :=
  (1 - q ^ 2) / (1 - 2 * q * Real.cos θ + q ^ 2)

/-- Polar radius of the real-analytic strictly convex counterexample domain `Ω_α`
(Theorem 1.1(2)): `r_α(θ) = 1 - α^{7/2} P_{1 - α}(θ)`. -/
noncomputable def poissonRadius (α θ : ℝ) : ℝ :=
  1 - α ^ ((7 : ℝ) / 2) * poissonKernel (1 - α) θ

/-! ### Fourier Coefficients, Hemisphere Jacobi DtN Operator, and Positive Kernel (Theorem 1.2) -/

/-- `m`-th real cosine Fourier coefficient `a_m = (1/π) ∫₀^{2π} f(θ) cos(m θ) dθ`. -/
noncomputable def fourierCos (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.cos ((m : ℝ) * θ)

/-- `m`-th real sine Fourier coefficient `b_m = (1/π) ∫₀^{2π} f(θ) sin(m θ) dθ`. -/
noncomputable def fourierSin (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.sin ((m : ℝ) * θ)

/-- Hemisphere Jacobi Dirichlet-to-Neumann operator:
`(𝒟_L f)(θ) = ∑_{m ≥ 1} ((m² - 1) / m) (a_m cos(m θ) + b_m sin(m θ))`. -/
noncomputable def dtnOp (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑' m : ℕ,
    ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
      (fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
       fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ))

/-- Minimum overhang magnitude `μ_-(f) = -min_{θ ∈ [0, 2π]} (𝒟_L f)(θ)`. -/
noncomputable def muMinus (f : ℝ → ℝ) : ℝ :=
  -(sInf (Set.image (dtnOp f) (Set.Icc 0 (2 * Real.pi))))

/-- Area-deficit Fourier quadratic form
`Λ_area(f) = (1/2) ∑_{m ≥ 2} ((m² - 1) / m²) (a_m² + b_m²)`. -/
noncomputable def lambdaArea (f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' m : ℕ,
    ((((m + 2 : ℕ) : ℝ) ^ 2 - 1) / ((m + 2 : ℕ) : ℝ) ^ 2) *
      ((fourierCos f (m + 2)) ^ 2 + (fourierSin f (m + 2)) ^ 2)

/-- Critical second-order area deficit `δ_crit(f) = μ_-(f)² - Λ_area(f)`. -/
noncomputable def deltaCrit (f : ℝ → ℝ) : ℝ :=
  (muMinus f) ^ 2 - lambdaArea f

/-- Positive integral kernel `(π - τ) sin τ` in Theorem 1.2(1) (`eq:pos-kernel`). -/
noncomputable def posKernel (τ : ℝ) : ℝ :=
  (Real.pi - τ) * Real.sin τ

/-- Even `2π`-periodic kernel `K(τ) = (1/(2π)) (1 - (π - τ) sin τ)` on `[0, 2π]`. -/
noncomputable def dtnKernelK (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 - posKernel τ)

/-! ### Exact Hemisphere Jacobi Eigenfunctions (Lemma 3.1(1)) -/

/-- Radial stereographic profile `u_m(t) / m` for the `m`-th hemisphere Jacobi eigenfunction
(`t = tan(φ/2)`): `t^m ((m + 1) + (m - 1) t²) / (m (1 + t²))`. -/
noncomputable def jacobiRadial (m : ℕ) (t : ℝ) : ℝ :=
  (1 / (m : ℝ)) * t ^ m * ((((m : ℝ) + 1) + ((m : ℝ) - 1) * t ^ 2) / (1 + t ^ 2))

/-- `m`-th hemisphere Jacobi eigenfunction `ψ_m(φ, θ) = jacobiRadial m (tan(φ/2)) cos(m θ)`. -/
noncomputable def jacobiEigenfunc (m : ℕ) (φ θ : ℝ) : ℝ :=
  jacobiRadial m (Real.tan (φ / 2)) * Real.cos ((m : ℝ) * θ)

end LopezCMC
