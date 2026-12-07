module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.NearDisk
public import LopezCMC.Defs.Thresholds

@[expose] public section

/-!
# Classical PDE, Elliptic Regularity, and Surface-Isoperimetry Bridges (Explicit Named `Prop` Hypotheses)

Zero custom Lean declarations of external facts are introduced anywhere in this library.
Every classical 2D elliptic PDE / Krylov--Nirenberg--Schauder / Lyapunov--Schmidt / Sard--coarea /
Barbosa--do Carmo bridge used in the full PDE conclusions of Theorems 1.1--1.4 and Appendix C
enters as an explicit named `Prop` hypothesis below, matching the paper's exact literature
citations (Gilbarg--Trudinger 2001, Barbosa--do Carmo 1978, Ripoll 2001, Lopez 2002).

All self-contained analytical, geometric, Fourier, positive-kernel, Jacobi-eigenfunction,
golden-ratio convex-envelope, and slice-adapted circumradius theorems are proved unconditionally
without any of these hypotheses.
-/

namespace LopezCMC

/-- **Classical Elliptic Flux-Overhang Bridge (Theorem 2.3 + Lemma 3.1(2)--(3),
Gilbarg--Trudinger 2001 Thms. 6.6, 6.14, 9.31, 12.4):**
For a sequence of near-circular ellipses `E_{ε_k}` (`ε_k → 0⁺`) admitting classical CMC-1
solutions `HasClassicalCMC1 (ellipseDomain (ε_k))`, the shifted-origin Krylov--Nirenberg--Schauder
bootstrap and `W^{2,4} ↪ C^{1,1/2}` error absorption yield vertical shifts `c_k → 0` and boundary
normal components `N₃(θ) ≥ 0` obeying `eq:n3-exp`, `eq:flux-id`, and `eq:w24-est` for all
sufficiently large `k`. -/
def NearDiskEllipseBridgeProp : Prop :=
  ∀ (ε_seq : ℕ → ℝ),
    (∀ k, 0 < ε_seq k) →
    (∀ δ > 0, ∃ K, ∀ k ≥ K, ε_seq k < δ) →
    (∀ k, HasClassicalCMC1 (ellipseDomain (ε_seq k))) →
    ∃ (c : ℕ → ℝ) (N3 : ℕ → ℝ → ℝ) (C_err : ℝ) (K₀ : ℕ),
      0 ≤ C_err ∧
      (∀ δ > 0, ∃ K, ∀ k ≥ K, |c k| < δ) ∧
      (∀ k ≥ K₀, ∀ θ, 0 ≤ N3 k θ) ∧
      (∀ k ≥ K₀, ∀ θ,
        |N3 k θ - (c k + (3 / 2 : ℝ) * ε_seq k * Real.cos (2 * θ))| ≤
          C_err * ((ε_seq k) ^ 2 + (c k) ^ 2)) ∧
      (∀ k ≥ K₀,
        |Real.pi * (c k) ^ 2 + (9 / 8 : ℝ) * Real.pi * (ε_seq k) ^ 2 -
            (polarPerim (ellipseRadius (ε_seq k)) - 2 * polarArea (ellipseRadius (ε_seq k)))| ≤
          C_err * (|c k| ^ 3 + (ε_seq k) ^ 2 * |c k| + (ε_seq k) ^ 3))

/-- **Classical Elliptic Flux-Overhang Bridge for the Poisson-Kernel Family `Ω_α`
(Theorem 2.3 + Lemma 3.1(2)--(3) + `eq:exact-ext`):**
If a sequence `α_k → 0⁺` admits classical CMC-1 solutions on `Ω_{α_k}`, then shifted-origin
`C^{2,1/4}` convergence and `W^{2,4}` error absorption yield `c_k → 0` and `N₃ ≥ 0` satisfying
the boundary normal expansion and flux balance (`eq:n3-exp`, `eq:flux-id`, `eq:w24-est`) for all
sufficiently large `k`. -/
def NearDiskPoissonBridgeProp : Prop :=
  ∀ (α_seq : ℕ → ℝ),
    (∀ k, 0 < α_seq k) →
    (∀ δ > 0, ∃ K, ∀ k ≥ K, α_seq k < δ) →
    (∀ k, HasClassicalCMC1 (polarDomain (poissonRadius (α_seq k)))) →
    ∃ (c : ℕ → ℝ) (N3 : ℕ → ℝ → ℝ) (C_err : ℝ) (K₀ : ℕ),
      0 ≤ C_err ∧
      (∀ δ > 0, ∃ K, ∀ k ≥ K, |c k| < δ) ∧
      (∀ k ≥ K₀, ∀ θ, 0 ≤ N3 k θ) ∧
      (∀ k ≥ K₀, ∀ θ,
        |N3 k θ - (c k + dtnOp (poissonRadius (α_seq k)) θ)| ≤
          C_err * ((c k) ^ 2 + |c k| * α_seq k + (α_seq k) ^ 3)) ∧
      (∀ k ≥ K₀,
        |Real.pi * (c k) ^ 2 +
            (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (dtnOp (poissonRadius (α_seq k)) θ) ^ 2) -
            (polarPerim (poissonRadius (α_seq k)) - 2 * polarArea (poissonRadius (α_seq k)))| ≤
          C_err * (|c k| ^ 3 + (c k) ^ 2 * α_seq k + |c k| * (α_seq k) ^ 3 + (α_seq k) ^ 5))

/-- **Classical Elliptic Flux-Overhang & Lyapunov--Schmidt Bridge for Theorem 1.2(2):**
For a `C²` periodic deformation family `R_ε(θ) = 1 + ε f(θ) + ε² g(θ) + o(ε²)` with
normalized second-order area deficit `δ`, packages:
(1) the non-existence flux-balance & `N₃ ≥ 0` consequence of Theorem 2.3 + Lemma 3.1(2)--(3); and
(2) the Lyapunov--Schmidt + IVT + degree-1 covering existence consequence (`Step 3`, Section 4)
whenever there exists a positive vertical shift `c_* > 0` balancing the flux (`c_*² = δ + Λ_area(f)`)
with strictly positive linearized boundary normal `c_* + (𝒟_L f)(θ) > 0` everywhere. -/
def NearDiskDichotomyBridgeProp (R : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  (∀ (ε_seq : ℕ → ℝ),
    (∀ k, 0 < ε_seq k) →
    (∀ η > 0, ∃ K, ∀ k ≥ K, ε_seq k < η) →
    (∀ k, HasClassicalCMC1 (polarDomain (R (ε_seq k)))) →
    ∃ (c : ℕ → ℝ) (N3 : ℕ → ℝ → ℝ),
      (∀ k θ, 0 ≤ N3 k θ) ∧
      (∀ η > 0, ∃ K, ∀ k ≥ K,
        (∀ θ, |N3 k θ - (c k + ε_seq k * dtnOp f θ)| ≤ η * (ε_seq k + |c k|)) ∧
        |(c k) ^ 2 - (ε_seq k) ^ 2 * (δ + lambdaArea f)| ≤ η * ((ε_seq k) ^ 2 + (c k) ^ 2))) ∧
  ((∃ c_star : ℝ, 0 < c_star ∧ c_star ^ 2 = δ + lambdaArea f ∧
      ∀ θ : ℝ, 0 < c_star + dtnOp f θ) →
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → HasClassicalCMC1 (polarDomain (R ε)))

/-- **Convex-Domain Continuity-Exhaustion & Coarea-Height Existence Bridge (Lemma 5.1(2) +
Sard/Coarea + Planar Isoperimetry, Gilbarg--Trudinger Thms. 6.6, 6.14, 13.8):**
For a bounded convex planar domain `Ω` of area `A = |Ω| < π`, if the golden-ratio height
bound `Ψ(√(A/π)) < 1/2` holds, then every rescaled smooth exhaustion `t Ω_k` stays uniformly
below `M_* = Ψ(√(A/π)) < 1/2`, and the half-cylinder barrier + continuity method produces a
classical CMC-1 solution on `Ω`. -/
def GoldenExistenceBridgeProp (Ω : Set (ℝ × ℝ)) (areaΩ : ℝ) : Prop :=
  0 < areaΩ → areaΩ < Real.pi →
    psiHeight (Real.sqrt (areaΩ / Real.pi)) < (1 / 2 : ℝ) →
    HasClassicalCMC1 Ω

/-- **Slice-Adapted Circumradius Continuity-Exhaustion Bridge (Theorem 1.4 & Appendix C,
Barbosa--do Carmo 1978 + Convex Perimeter/Area Monotonicity + Lemma 5.1):**
For a bounded convex planar domain `Ω` with circumradius `R_circ(Ω) = R ∈ (0, 0.89]`,
if there exists `ε₀ > 0` such that `L_seg(max(R, √3/2)) ≤ √3 π - 2 ε₀` (resp.
`A_seg(max(R, √3/2)) ≤ π R_max² - 2 ε₀`), and if the Case-2 slice-shift and circumscribed-cap
height ceiling hold uniformly for all `tR ∈ (0, R]`, then `HasClassicalCMC1 Ω`. -/
def CircumradiusExistenceBridgeProp (Ω : Set (ℝ × ℝ)) (R : ℝ) : Prop :=
  0 < R → R < (89 : ℝ) / 100 →
    (∃ ε₀ > 0, ∃ δ₂ > 0,
      Lseg (max R (Real.sqrt 3 / 2)) ≤ Real.sqrt 3 * Real.pi - 2 * ε₀ ∧
      ∀ s, 0 < s → s ≤ R →
        etaCircExt s + δ₂ ≤ 1 ∧
        Real.sqrt (1 - (etaCircExt s + δ₂) ^ 2) - Real.sqrt (1 - s ^ 2) ≤
          (1 / 2 : ℝ) - (1 / 2 : ℝ) * δ₂ ^ 2) →
    HasClassicalCMC1 Ω

/-- **Elementary Surface-Isoperimetry-Free Circumradius Bridge (Appendix C):**
Same slice-adapted continuity-exhaustion bridge replacing Barbosa--do Carmo's perimeter test
by Theorem 1.3's golden-ratio area threshold `π R_max²`. -/
def ElemCircumradiusBridgeProp (Ω : Set (ℝ × ℝ)) (R : ℝ) : Prop :=
  0 < R → R < (89 : ℝ) / 100 →
    (∃ ε₀ > 0, ∃ δ₂ > 0,
      Aseg (max R (Real.sqrt 3 / 2)) ≤ Real.pi * Rmax ^ 2 - 2 * ε₀ ∧
      ∀ s, 0 < s → s ≤ R →
        etaCircExt s + δ₂ ≤ 1 ∧
        Real.sqrt (1 - (etaCircExt s + δ₂) ^ 2) - Real.sqrt (1 - s ^ 2) ≤
          (1 / 2 : ℝ) - (1 / 2 : ℝ) * δ₂ ^ 2) →
    HasClassicalCMC1 Ω

end LopezCMC
