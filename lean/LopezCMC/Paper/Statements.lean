module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.NearDisk
public import LopezCMC.Defs.Thresholds
public import LopezCMC.Defs.ExternalInputs
import LopezCMC.Proofs.HemisphereAndAlgebra
import LopezCMC.Proofs.JacobiDtN
import LopezCMC.Proofs.PositiveKernel
import LopezCMC.Proofs.EllipseCore
import LopezCMC.Proofs.PoissonCore
import LopezCMC.Proofs.NearDiskBridges
import LopezCMC.Proofs.GoldenEnvelope
import LopezCMC.Proofs.GoldenHeight
import LopezCMC.Proofs.Circumradius
import LopezCMC.Proofs.ElemCircumradius
import LopezCMC.Proofs.BarriersAndBounds

@[expose] public section

/-!
# Frozen Statements of All Claims in the Paper

Canonical statement file for *Lopez's (2002/2025) Sharp Threshold Problem for Constant Mean
Curvature Graphs Has a Negative Answer*. Every numbered theorem, lemma, equation, and
substantive in-text mathematical claim (22 mapped declarations: 16 unconditional + 6
`PROVED-GIVEN` explicit classical PDE/isoperimetry bridge hypotheses, plus 1 unmapped open
conjecture `NC01`) is stated cleanly against `LopezCMC.Defs`.
-/

namespace LopezCMC.Paper

open LopezCMC
open scoped ContDiff

/-! ### Non-Vacuity Sanity Check: Unit Hemisphere -/

/-- The upper unit hemisphere `v₀(x, y) = √(1 - x² - y²)` is a classical CMC-1 solution on
the unit disk `B_1`, certifying non-vacuity of `IsClassicalCMC1Sol` and `HasClassicalCMC1`. -/
theorem hemisphere_is_cmc1_sol :
    IsClassicalCMC1Sol unitDisk hemisphereGraph ∧ HasClassicalCMC1 unitDisk := by
  exact LopezCMC.Proofs.hemisphere_is_cmc1_sol_proved

/-! ### Section 1 & 3: Refutation of Lopez's Problem 4.1 (Theorem 1.1) -/

/-- Theorem 1.1(1) (Ellipse geometry, flux deficit, and overhang constants):
for every `ε ∈ (0, 1)`, `|E_ε| = π (1 - ε²) < π`; for all small `ε > 0`,
`L(E_ε) = 2 π (1 + ε²/4) + O(ε⁴)` and `L(E_ε) - 2 |E_ε| = (5/2) π ε² + O(ε⁴)`;
moreover `δ_crit(cos 2θ) = 15/8 > 1` and `√(11/8) - 3/2 < 0`. -/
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
  exact LopezCMC.Proofs.thm_1_1_ellipse_core_proved

/-- Theorem 1.1(1) (Non-existence of classical CMC-1 solutions on near-circular ellipses `E_ε`
given the classical elliptic flux-overhang bridge): for all sufficiently small `ε > 0`,
`|E_ε| < π` yet `E_ε` admits no classical CMC-1 solution. -/
theorem thm_1_1_ellipses_nonexistence (hBridge : NearDiskEllipseBridgeProp) :
    ∃ ε₀ > 0, ε₀ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      polarArea (ellipseRadius ε) < Real.pi ∧ ¬ HasClassicalCMC1 (ellipseDomain ε) := by
  exact LopezCMC.Proofs.thm_1_1_ellipses_nonexistence_proved hBridge

/-- Theorem 1.1(2) (Real-analytic strictly convex Poisson-kernel family `Ω_α`, simultaneous
disk-bound refutation geometry, exact flux-energy cancellation, and DtN overhang):
for all sufficiently small `α > 0`, `r_α(θ) = 1 - α^{7/2} P_{1-α}(θ)` is real-analytic (`C^ω`),
strictly convex (`κ_α > 0`), satisfies `r_α(θ) ≤ 1 - (1/2) α^{9/2} < 1` (hence `R_circ < 1` and
`diam ≤ 2 - α^{9/2} < 2`), `|Ω_α| < π`, `L(Ω_α) < 2π`, exact flux-energy cancellation at `α⁴`,
and exact boundary overhang `(𝒟_L r_α)(0)` dominating `√2 α^{7/4}`. -/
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
  exact LopezCMC.Proofs.thm_1_1_poisson_core_proved

/-- Theorem 1.1(2) (Simultaneous non-existence of classical CMC-1 solutions on `Ω_α` given
the classical elliptic flux-overhang bridge): for all sufficiently small `α > 0`, the
real-analytic strictly convex domain `Ω_α` satisfies `|Ω_α| < π`, `L(Ω_α) < 2π`,
`diam(Ω_α) ≤ 2 - α^{9/2} < 2`, and `R_circ(Ω_α) ≤ 1 - (1/2) α^{9/2} < 1`, yet admits no
classical CMC-1 solution. -/
theorem thm_1_1_poisson_nonexistence (hBridge : NearDiskPoissonBridgeProp) :
    ∃ α₀ > 0, α₀ < (1 / 10 : ℝ) ∧ ∀ α : ℝ, 0 < α → α < α₀ →
      ContDiff ℝ ω (poissonRadius α) ∧
      (∀ θ : ℝ, 0 < polarCurvature (poissonRadius α) θ) ∧
      polarArea (poissonRadius α) < Real.pi ∧
      polarPerim (poissonRadius α) < 2 * Real.pi ∧
      (∀ p ∈ polarDomain (poissonRadius α), ∀ q ∈ polarDomain (poissonRadius α),
        distSq2D p q < (2 - α ^ ((9 : ℝ) / 2)) ^ 2) ∧
      ¬ HasClassicalCMC1 (polarDomain (poissonRadius α)) := by
  exact LopezCMC.Proofs.thm_1_1_poisson_nonexistence_proved hBridge

/-! ### Section 1 & 4: Positive-Kernel Identity and Sharp Near-Disk Dichotomy (Theorem 1.2) -/

/-- Theorem 1.2(1) (`eq:pos-kernel`, Exact positive-kernel identity & universal first-order
instability of the unit disk): for every `2π`-periodic `f ∈ C²(ℝ)` with `∫₀^{2π} f = 0` and
at least one nonzero Fourier mode of order `m ≥ 2`, setting `w(θ) = (𝒟_L f)(θ) + μ_-(f) ≥ 0`,
we have `δ_crit(f) = (1/(4π²)) ∫₀^{2π} ∫₀^{2π} (π - τ) sin τ · w(θ) w(θ - τ) dτ dθ > 0`. -/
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
  exact LopezCMC.Proofs.thm_1_2_positive_kernel_proved f hf_c2 hf_per hf_mean hf_mode

/-- Theorem 1.2(2) (Sharp near-disk solvability dichotomy given the classical elliptic &
Lyapunov--Schmidt bridge): for any `2π`-periodic `f ∈ C²(ℝ)` with mean `0` and a nonzero
mode `m ≥ 2`, `δ_crit(f) > 0`, `δ < δ_crit(f)` forces non-existence for all small `ε > 0`,
and `δ > δ_crit(f)` yields existence for all small `ε > 0`. -/
theorem thm_1_2_dichotomy (R : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (δ : ℝ)
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_mean : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0)
    (hf_mode : ∃ m : ℕ, 2 ≤ m ∧ (fourierCos f m ≠ 0 ∨ fourierSin f m ≠ 0))
    (hBridge : NearDiskDichotomyBridgeProp R f δ) :
    0 < deltaCrit f ∧
    (δ < deltaCrit f →
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ¬ HasClassicalCMC1 (polarDomain (R ε))) ∧
    (δ > deltaCrit f →
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → HasClassicalCMC1 (polarDomain (R ε))) := by
  exact LopezCMC.Proofs.thm_1_2_dichotomy_proved R f δ hf_c2 hf_per hf_mean hf_mode hBridge

/-- Section 4, Step 1 (`eq:fourier-cancel`, Exact Fourier cancellation):
for every `2π`-periodic `f ∈ C²(ℝ)` and any `g_bar : ℝ`, setting
`δ = -2 g_bar - (1/2) ∑_{m ≥ 1} (a_m² + b_m²)`, the `(m² - 2)` perimeter-area flux terms
and the `m = 1` translation mode cancel identically against `(1/(2π)) ‖𝒟_L f‖_{L²}²`, leaving
`δ + Λ_area(f)`. -/
theorem thm_1_2_fourier_cancel (f : ℝ → ℝ) (g_bar : ℝ)
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    (-2 * g_bar +
      (1 / 2 : ℝ) * ∑' m : ℕ,
        ((((m + 1 : ℕ) : ℝ) ^ 2 - 2) *
          ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2))) -
    (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (dtnOp f θ) ^ 2) =
      (-2 * g_bar -
        (1 / 2 : ℝ) * ∑' m : ℕ,
          ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2)) +
      lambdaArea f := by
  exact LopezCMC.Proofs.thm_1_2_fourier_cancel_proved f g_bar hf_c2 hf_per

/-! ### Section 2 & 3: Hemisphere Jacobi Eigenfunctions and Shifted-Origin Transversality -/

/-- Lemma 3.1(1) (`eq:dtn-spec`, Exact hemisphere Jacobi eigenfunctions and DtN spectrum):
for every integer `m ≥ 1`, `u_m(t) = jacobiRadial m t` satisfies the stereographic Jacobi ODE
`((1 + t²)² / 4) (u_m''(t) + u_m'(t)/t - m² u_m(t)/t²) + 2 u_m(t) = 0` on `(0, 1)`,
boundary normalization `u_m(1) = 1`, exact equatorial derivative `u_m'(1) = (m² - 1)/m`,
and orthogonality `∫₀^{2π} ψ_m(φ, θ) cos φ dθ = 0`. -/
theorem lem_3_1_jacobi_eigenfuncs (m : ℕ) (hm : 1 ≤ m) :
    (∀ t : ℝ, 0 < t → t < 1 →
      ((1 + t ^ 2) ^ 2 / 4) *
        (deriv (deriv (jacobiRadial m)) t + deriv (jacobiRadial m) t / t -
          ((m : ℝ) ^ 2 / t ^ 2) * jacobiRadial m t) +
      2 * jacobiRadial m t = 0) ∧
    jacobiRadial m 1 = 1 ∧
    HasDerivAt (jacobiRadial m) ((((m : ℝ) ^ 2 - 1) / (m : ℝ))) 1 ∧
    (∀ φ : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), jacobiEigenfunc m φ θ * Real.cos φ = 0) := by
  exact LopezCMC.Proofs.lem_3_1_jacobi_eigenfuncs_proved m hm

/-- Lemma 2.1(1)--(2) (Pointwise `v ≤ N₃ ≤ 1` gradient and auxiliary Lipschitz bounds):
whenever `0 < v ≤ (1 + g²)^{-1/2}`, we have `v ≤ 1`, `|g| ≤ √(1 - v²) / v`, and for every
`η > 0`, `v |g| / √(1 + η - v²) ≤ 1`. -/
theorem lem_2_1_pointwise_gradient (v g : ℝ) (hv : 0 < v)
    (hle : v ≤ 1 / Real.sqrt (1 + g ^ 2)) :
    v ≤ 1 ∧
    |g| ≤ Real.sqrt (1 - v ^ 2) / v ∧
    ∀ η : ℝ, 0 < η → v * |g| / Real.sqrt (1 + η - v ^ 2) ≤ 1 := by
  exact LopezCMC.Proofs.lem_2_1_pointwise_gradient_proved v g hv hle

/-- Theorem 2.3, Step 1 (`eq:support-bound` & `eq:radial-grad`, Shifted-origin transversality):
from `r ≥ 1/2`, `v > 0`, and the moving-plane cone bound `-(x · g) / r > (1/2) |g|`, the
shifted support function from `O_a = (0, 0, -1/4)` satisfies `⟨P - O_a, N⟩ ≥ 1/4`; and
whenever `⟨P - O_a, N⟩ ≥ 1/4` and `e^u ≤ 2`, the radial-graph gradient satisfies
`√(1 + |∇ u|²) ≤ 8` and `|∇ u| ≤ √63 < 8`. -/
theorem thm_2_3_shifted_transversality :
    (∀ (r v gnorm radDot : ℝ),
      (1 / 2 : ℝ) ≤ r → 0 < v → 0 ≤ gnorm → (1 / 2 : ℝ) * gnorm < radDot →
      (1 / 4 : ℝ) ≤ (r * radDot + v + (1 / 4 : ℝ)) / Real.sqrt (1 + gnorm ^ 2)) ∧
    (∀ (eu supp gradNorm : ℝ),
      0 < supp → (1 / 4 : ℝ) ≤ supp → 0 ≤ eu → eu ≤ 2 → 0 ≤ gradNorm →
      Real.sqrt (1 + gradNorm ^ 2) = eu / supp →
      gradNorm ≤ Real.sqrt 63 ∧ gradNorm < 8) := by
  exact LopezCMC.Proofs.thm_2_3_shifted_transversality_proved

/-! ### Section 5: Golden-Ratio Coarea Height Theorem and Area Threshold (Theorem 1.3) -/

/-- Theorem 1.3, Steps 2--3 (Golden-ratio lower convex envelope `φ**` and perimeter-monotonicity):
`u_* = (√5 - 1)/2` solves `u_*² + u_* = 1`; `φ**` is `C¹` on `(0, 1)`, convex on `(0, 1]`,
satisfies `φ**(u) ≤ φ(u) = √(1 - u²)/u` on `(0, 1]`; and for every `a > 0`,
`p ↦ p φ**(2a/p)` is strictly increasing on `(2a, ∞)`. -/
theorem thm_1_3_golden_envelope :
    uStar ^ 2 + uStar = 1 ∧
    0 < uStar ∧ uStar < Real.sqrt ((2 : ℝ) / 3) ∧ uStar < 1 ∧
    ContDiffOn ℝ 1 phiEnv (Set.Ioo 0 1) ∧
    ContinuousOn phiEnv (Set.Ioc 0 1) ∧
    ConvexOn ℝ (Set.Ioc 0 1) phiEnv ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) 1, phiEnv u ≤ phiCoarea u) ∧
    (∀ a : ℝ, 0 < a → StrictMonoOn (fun p => p * phiEnv (2 * a / p)) (Set.Ioi (2 * a))) := by
  exact LopezCMC.Proofs.thm_1_3_golden_envelope

/-- Theorem 1.3, Steps 3--4 (`eq:psi-height`, Coarea ODE height bound, and `R_max` certificate):
(1) `∫₀^R (φ**(r))⁻¹ dr = Ψ(R)` for every `R ∈ (0, 1)`;
(2) any continuous non-increasing `a : [0, M] → [0, π R²]` with `a(0) = π R²`, `a(M) = 0`,
`a > 0` on `[0, M)`, and `-a'(t) ≥ 2 √(π a(t)) φ**(√(a(t)/π))` on `(0, M)` satisfies `M ≤ Ψ(R)`;
(3) `Ψ` is strictly increasing on `(0, 1)` with unique root `R_max ∈ (0, 1)` of `Ψ(R_max) = 1/2`,
satisfying `0.85271153 < R_max < 0.85271154` and `0.72711697 < R_max² < 0.72711698`. -/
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
  exact LopezCMC.Proofs.thm_1_3_golden_height_and_rmax

/-- Theorem 1.3(2) (Improved convex area existence threshold given the coarea-continuity bridge):
every bounded convex domain `Ω` with `0 < |Ω| < R_max² π` admits a classical CMC-1 solution. -/
theorem thm_1_3_golden_existence (Ω : Set (ℝ × ℝ)) (areaΩ : ℝ)
    (hpos : 0 < areaΩ) (hlt : areaΩ < Rmax ^ 2 * Real.pi)
    (hBridge : GoldenExistenceBridgeProp Ω areaΩ) :
    HasClassicalCMC1 Ω := by
  exact LopezCMC.Proofs.thm_1_3_golden_existence Ω areaΩ hpos hlt hBridge

/-! ### Section 6 & Appendix C: Slice-Adapted Circumradius Thresholds (Theorem 1.4 & App. C) -/

/-- Theorem 1.4, Step 1 & Case 2 (Strict monotonicity of `L_seg`, unique root
`R_crit = 0.87792173... > √3/2`, exact perimeter derivative, and uniform slice ceiling):
on `[√3/2, 0.89]`, `c(s) < 4/5 < s`, `L_seg` is strictly increasing with unique root
`R_crit ∈ (0.87792173, 0.87792174)` of `L_seg(R_crit) = √3 π`; `d/dx_p L_seg(s, x_p) ∈ [-2, 0]`;
and for every `R < 0.89`, `δ₂ ∈ (0, 1/2)`, and `s ∈ (0, R]`, the circumscribed cap height along
the inward slice stays strictly below `1/2 - δ₂²/2`. -/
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
  exact LopezCMC.Proofs.thm_1_4_circumradius_core

/-- Theorem 1.4 (Circumradius existence breaking past `√3/2` given the slice-adapted bridge):
every bounded convex domain `Ω` with `0 < R_circ(Ω) < R_crit` admits a classical CMC-1 solution. -/
theorem thm_1_4_circumradius_existence (Ω : Set (ℝ × ℝ)) (R R_crit : ℝ)
    (hR_crit_mem : R_crit ∈ Set.Ioo (Real.sqrt 3 / 2) ((89 : ℝ) / 100))
    (hR_crit_eq : Lseg R_crit = Real.sqrt 3 * Real.pi)
    (hR_pos : 0 < R) (hR_lt : R < R_crit)
    (hBridge : CircumradiusExistenceBridgeProp Ω R) :
    HasClassicalCMC1 Ω := by
  exact LopezCMC.Proofs.thm_1_4_circumradius_existence Ω R R_crit hR_crit_mem hR_crit_eq hR_pos hR_lt hBridge

/-- Appendix C (Elementary surface-isoperimetry-free circumradius threshold
`R_crit,elem = 0.87693602... > √3/2` and exact area derivative):
`A_seg` is strictly increasing on `[√3/2, 0.89]` with unique root
`R_elem ∈ (0.87693602, 0.87693603)` of `A_seg(R_elem) = π R_max²`, and
`d/dx_p A_seg(s, x_p) = -2 √(s² - x_p²) ∈ [-2s, 0]`. -/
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
  exact LopezCMC.Proofs.app_c_elem_circumradius_core

/-- Appendix C (Elementary circumradius existence given the surface-isoperimetry-free bridge):
every bounded convex domain `Ω` with `0 < R_circ(Ω) < R_crit,elem` admits a classical CMC-1
solution. -/
theorem app_c_elem_circumradius_existence (Ω : Set (ℝ × ℝ)) (R R_elem : ℝ)
    (hR_elem_mem : R_elem ∈ Set.Ioo (Real.sqrt 3 / 2) ((89 : ℝ) / 100))
    (hR_elem_eq : Aseg R_elem = Real.pi * Rmax ^ 2)
    (hR_pos : 0 < R) (hR_lt : R < R_elem)
    (hBridge : ElemCircumradiusBridgeProp Ω R) :
    HasClassicalCMC1 Ω := by
  exact LopezCMC.Proofs.app_c_elem_circumradius_existence Ω R R_elem hR_elem_mem hR_elem_eq hR_pos hR_lt hBridge

/-! ### Section 5, 6, 1, & 7: Half-Cylinder Barrier PDE, Barbosa--do Carmo Branch, & Width Bound -/

/-- Lemma 5.1(1) (Explicit horizontal half-cylinder barrier PDE and boundary slope):
for `x₀ ∈ (0, 1/2)`, `ψ(x) = halfCylCap x₀ x` satisfies `ψ(0) = 0`,
`ψ(x₀) = 1/2 - √(1/4 - x₀²)`, exact boundary slope `ψ'(0) = x₀ / √(1/4 - x₀²)` (matching
`√(M_*(1 - M_*)) / (1/2 - M_*)` when `x₀ = √(M_*(1 - M_*))`), and exact 1D CMC-1 PDE
`(ψ' / √(1 + (ψ')²))' = -2` on `(0, x₀)`. -/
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
  exact LopezCMC.Proofs.lem_5_1_half_cylinder_pde

/-- Section 1 (Strict threshold chain `(3) ⇒ (2) ⇒ (1)` and Bieberbach diameter corollary):
Cauchy's perimeter bound `L ≤ π D`, planar isoperimetry `4 π A ≤ L²`, and Bieberbach's
isodiametric bound `4 A ≤ π D²` imply the strict threshold chain and `2 R_max ∈ (1.70542307, 1.70542308)`. -/
theorem sec_1_isoperimetric_chain :
    (∀ (A L D H : ℝ), 0 ≤ A → 0 ≤ L → 0 ≤ D → H ≠ 0 →
      L ≤ Real.pi * D → 4 * Real.pi * A ≤ L ^ 2 →
      (D * |H| < 2 → L * |H| < 2 * Real.pi) ∧
      (L * |H| < 2 * Real.pi → A * H ^ 2 < Real.pi) ∧
      (D * |H| < Real.sqrt 3 → L * |H| < Real.sqrt 3 * Real.pi)) ∧
    (∀ (A D H : ℝ), 0 ≤ A → 0 ≤ D → H ≠ 0 → 4 * A ≤ Real.pi * D ^ 2 →
      D * |H| < 2 * Rmax → A * H ^ 2 < Rmax ^ 2 * Real.pi) ∧
    ((170542307 : ℝ) / 100000000 < 2 * Rmax ∧ 2 * Rmax < (170542308 : ℝ) / 100000000) := by
  exact LopezCMC.Proofs.sec_1_isoperimetric_chain

/-- Section 6, Case 1 (Barbosa--do Carmo lower-branch area bound):
for `0 < ε₀ < √3 π` and `A ∈ [0, 2π]` satisfying `4 π A - A² ≤ (√3 π - ε₀)²`,
we have `A ≤ 2 π - √(4 π² - (√3 π - ε₀)²) < π`, keeping `A / (2π) < 1/2`. -/
theorem sec_6_barbosa_lower_branch (ε₀ A : ℝ)
    (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < Real.sqrt 3 * Real.pi)
    (hA_nonneg : 0 ≤ A) (hA_le : A ≤ 2 * Real.pi)
    (hBdC : 4 * Real.pi * A - A ^ 2 ≤ (Real.sqrt 3 * Real.pi - ε₀) ^ 2) :
    A ≤ 2 * Real.pi - Real.sqrt (4 * Real.pi ^ 2 - (Real.sqrt 3 * Real.pi - ε₀) ^ 2) ∧
    2 * Real.pi - Real.sqrt (4 * Real.pi ^ 2 - (Real.sqrt 3 * Real.pi - ε₀) ^ 2) < Real.pi := by
  exact LopezCMC.Proofs.sec_6_barbosa_lower_branch ε₀ A hε₀_pos hε₀_lt hA_nonneg hA_le hBdC

/-- Section 7 (Necessity of minimal width `w ≤ 1` via long rectangles violating Heinz's flux
condition): for every `w > 1` and `L₁ > max w (w / (w - 1))`, the rectangle `[0, L₁] × [0, w]`
has `2 · (L₁ w) > 2 (L₁ + w)`, proving `c_width^* ≤ 1`. -/
theorem sec_7_width_necessity (w L₁ : ℝ) (hw : 1 < w) (hL₁ : max w (w / (w - 1)) < L₁) :
    2 * (L₁ * w) > 2 * (L₁ + w) := by
  exact LopezCMC.Proofs.sec_7_width_necessity w L₁ hw hL₁

end LopezCMC.Paper
