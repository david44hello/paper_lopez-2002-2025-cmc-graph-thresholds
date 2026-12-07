module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.NearDisk
import LopezCMC.Proofs.PositiveKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Track A, `C04`: Real-Analytic Strictly Convex Poisson-Kernel Family `Ω_α` (Theorem 1.1(2))

Proves `thm_1_1_poisson_core_proved`:
- Real-analyticity `ContDiff ℝ ω (poissonRadius α)` for `α ∈ (0, α₀)`;
- Radius bounds `0 < r_α(θ) ≤ 1 - (1/2) α^{9/2}` and strict diameter bound
  `distSq2D p q < (2 - α^{9/2})²` on `polarDomain (poissonRadius α)`;
- Strict convexity `polarCurvature (poissonRadius α) θ > 0`;
- Exact Fourier series of `poissonKernel q` and its derivative, Parseval identities,
  area `|Ω_α| = π - 2π α^{7/2} + O(α^6) < π`,
  perimeter `L(Ω_α) = 2π - 2π α^{7/2} + (π/2) α^4 + O(α^5) < 2π`,
  flux `L(Ω_α) - 2 |Ω_α| = 2π α^{7/2} + (π/2) α^4 + O(α^5)`,
  DtN energy `(1/2) ∫ (𝒟_L r_α)² = (π/2) α^4 + O(α^5)`,
  exact overhang `(𝒟_L r_α)(0) = -2 α^{7/2} ((1 - α)/α² - log(1/α))`,
  and `√2 α^{7/4} - 2 α^{3/2} < 0`.
-/

namespace LopezCMC.Proofs

open LopezCMC
open scoped ContDiff

/-! ### Elementary Geometric & Weighted Power Series Sums (via Telescoping) -/

/-- Exact sum `∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) = r / (1 - r)²` for `|r| < 1`. -/
private lemma hasSum_nat_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) (r / (1 - r) ^ 2) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs]
  have hs0 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hgeom : Summable (fun m : ℕ => r ^ (m + 1)) :=
    ((summable_geometric_of_abs_lt_one hr).mul_left r).congr fun m => (pow_succ' r m).symm
  have hgeom_val : ∑' m : ℕ, r ^ (m + 1) = r / (1 - r) := by
    have hfun : (fun m : ℕ => r ^ (m + 1)) = fun m => r * r ^ m := funext fun m => pow_succ' r m
    rw [hfun, tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]
  have htele : (1 - r) * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) = r / (1 - r) := by
    have hsub : (1 - r) * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) =
        (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) -
        (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 2)) := by
      rw [sub_mul, one_mul, ← tsum_mul_left]
      congr 2; funext m; ring
    have hshift : ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) =
        r + ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * r ^ (m + 2) := by
      rw [hs.tsum_eq_zero_add]
      simp only [zero_add, Nat.cast_one, one_mul, pow_one]
    have hs1 : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * r ^ (m + 2)) :=
      (summable_nat_add_iff 1).mpr hs
    have hs2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * r ^ (m + 2)) :=
      (hs.mul_left r).congr fun m => by ring
    rw [hsub, hshift, add_sub_assoc, ← hs1.tsum_sub hs2]
    have hdiff : (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * r ^ (m + 2) - ((m + 1 : ℕ) : ℝ) * r ^ (m + 2)) =
        fun m => r ^ (m + 2) := by
      funext m; push_cast; ring
    rw [hdiff]
    have hg := hgeom.tsum_eq_zero_add
    rw [hgeom_val] at hg
    simpa [pow_one] using hg.symm
  have h1r : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  have hval : ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) = r / (1 - r) ^ 2 := by
    calc ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)
        = (1 - r)⁻¹ * ((1 - r) * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) := by
          rw [inv_mul_cancel_left₀ h1r]
      _ = (1 - r)⁻¹ * (r / (1 - r)) := by rw [htele]
      _ = r / (1 - r) ^ 2 := by field_simp [h1r]
  rw [← hval]
  exact hs.hasSum

/-- Complex version `∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * z ^ (m + 1) = z / (1 - z)²` for `‖z‖ < 1`. -/
private lemma hasSum_nat_mul_pow_complex {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℂ) * z ^ (m + 1)) (z / (1 - z) ^ 2) := by
  have hs0 : Summable (fun n : ℕ => (n : ℂ) * z ^ n) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hz
  have hs : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℂ) * z ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hgeom : Summable (fun m : ℕ => z ^ (m + 1)) :=
    ((summable_geometric_of_norm_lt_one hz).mul_left z).congr fun m => (pow_succ' z m).symm
  have hgeom_val : ∑' m : ℕ, z ^ (m + 1) = z / (1 - z) := by
    have hfun : (fun m : ℕ => z ^ (m + 1)) = fun m => z * z ^ m := funext fun m => pow_succ' z m
    rw [hfun, tsum_mul_left, tsum_geometric_of_norm_lt_one hz, div_eq_mul_inv]
  have htele : (1 - z) * (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * z ^ (m + 1)) = z / (1 - z) := by
    have hsub : (1 - z) * (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * z ^ (m + 1)) =
        (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * z ^ (m + 1)) -
        (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * z ^ (m + 2)) := by
      rw [sub_mul, one_mul, ← tsum_mul_left]
      congr 2; funext m; ring
    have hshift : ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * z ^ (m + 1) =
        z + ∑' m : ℕ, ((m + 2 : ℕ) : ℂ) * z ^ (m + 2) := by
      rw [hs.tsum_eq_zero_add]
      simp only [zero_add, Nat.cast_one, one_mul, pow_one]
    have hs1 : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℂ) * z ^ (m + 2)) :=
      (summable_nat_add_iff 1).mpr hs
    have hs2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℂ) * z ^ (m + 2)) :=
      (hs.mul_left z).congr fun m => by ring
    rw [hsub, hshift, add_sub_assoc, ← hs1.tsum_sub hs2]
    have hdiff : (fun m : ℕ => ((m + 2 : ℕ) : ℂ) * z ^ (m + 2) - ((m + 1 : ℕ) : ℂ) * z ^ (m + 2)) =
        fun m => z ^ (m + 2) := by
      funext m; push_cast; ring
    rw [hdiff]
    have hg := hgeom.tsum_eq_zero_add
    rw [hgeom_val] at hg
    simpa [pow_one] using hg.symm
  have h1z : 1 - z ≠ 0 := by
    intro h
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    rw [hz1, norm_one] at hz
    exact lt_irrefl _ hz
  have hval : ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * z ^ (m + 1) = z / (1 - z) ^ 2 := by
    calc ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * z ^ (m + 1)
        = (1 - z)⁻¹ * ((1 - z) * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * z ^ (m + 1)) := by
          rw [inv_mul_cancel_left₀ h1z]
      _ = (1 - z)⁻¹ * (z / (1 - z)) := by rw [htele]
      _ = z / (1 - z) ^ 2 := by field_simp [h1z]
  rw [← hval]
  exact hs.hasSum

/-- Exact sum `∑' m : ℕ, ((m + 1 : ℕ) : ℝ)² * r ^ (m + 1) = r (1 + r) / (1 - r)³` for `|r| < 1`. -/
private lemma hasSum_nat_sq_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 1)) (r * (1 + r) / (1 - r) ^ 3) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs]
  have hs0 : Summable (fun n : ℕ => ((n : ℝ) ^ 2) * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hs : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hlin := hasSum_nat_mul_pow hr
  have hgeom : Summable (fun m : ℕ => r ^ (m + 1)) :=
    ((summable_geometric_of_abs_lt_one hr).mul_left r).congr fun m => (pow_succ' r m).symm
  have hgeom_val : ∑' m : ℕ, r ^ (m + 1) = r / (1 - r) := by
    have hfun : (fun m : ℕ => r ^ (m + 1)) = fun m => r * r ^ m := funext fun m => pow_succ' r m
    rw [hfun, tsum_mul_left, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]
  have h1r : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  have htele :
      (1 - r) * (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 1)) = r * (1 + r) / (1 - r) ^ 2 := by
    have hsub : (1 - r) * (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 1)) =
        (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 1)) -
        (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 2)) := by
      rw [sub_mul, one_mul, ← tsum_mul_left]
      congr 2; funext m; ring
    have hshift : ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 1) =
        r + ∑' m : ℕ, (((m + 2 : ℕ) : ℝ) ^ 2) * r ^ (m + 2) := by
      rw [hs.tsum_eq_zero_add]
      simp only [zero_add, Nat.cast_one, one_pow, one_mul, pow_one]
    have hs1 : Summable (fun m : ℕ => (((m + 2 : ℕ) : ℝ) ^ 2) * r ^ (m + 2)) :=
      (summable_nat_add_iff 1).mpr hs
    have hs2 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 2)) :=
      (hs.mul_left r).congr fun m => by ring
    rw [hsub, hshift, add_sub_assoc, ← hs1.tsum_sub hs2]
    have hdiff :
        (fun m : ℕ => (((m + 2 : ℕ) : ℝ) ^ 2) * r ^ (m + 2) - (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 2)) =
        fun m => (2 * r) * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) + r * r ^ (m + 1) := by
      funext m; push_cast; ring
    rw [hdiff, (hlin.summable.mul_left (2 * r)).tsum_add (hgeom.mul_left r),
        tsum_mul_left, tsum_mul_left, hlin.tsum_eq, hgeom_val]
    field_simp [h1r]
    ring
  have hval : ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 1) = r * (1 + r) / (1 - r) ^ 3 := by
    calc ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 1)
        = (1 - r)⁻¹ * ((1 - r) * ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2) * r ^ (m + 1)) := by
          rw [inv_mul_cancel_left₀ h1r]
      _ = (1 - r)⁻¹ * (r * (1 + r) / (1 - r) ^ 2) := by rw [htele]
      _ = r * (1 + r) / (1 - r) ^ 3 := by field_simp [h1r]
  rw [← hval]
  exact hs.hasSum

/-! ### Exact Fourier Series and Derivatives of `poissonKernel q` -/

private lemma poissonDenom_ge {q : ℝ} (hq0 : 0 ≤ q) (θ : ℝ) :
    (1 - q) ^ 2 ≤ 1 - 2 * q * Real.cos θ + q ^ 2 := by
  have hc : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

private lemma poissonDenom_le {q : ℝ} (hq0 : 0 ≤ q) (θ : ℝ) :
    1 - 2 * q * Real.cos θ + q ^ 2 ≤ (1 + q) ^ 2 := by
  have hc : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  nlinarith

private lemma poissonDenom_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (θ : ℝ) :
    0 < 1 - 2 * q * Real.cos θ + q ^ 2 :=
  lt_of_lt_of_le (by nlinarith) (poissonDenom_ge hq0 θ)

private lemma complex_mul_exp_pow (q θ : ℝ) (n : ℕ) :
    ((q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n =
      ((q ^ n * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) +
      ((q ^ n * Real.sin ((n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hmul : (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow]
  push_cast
  ring

/-- Exact cosine Fourier series of the periodic Poisson kernel:
`P_q(θ) = 1 + 2 ∑' m : ℕ, q^{m+1} cos((m+1) θ)` for `0 ≤ q < 1`. -/
lemma poissonKernel_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (θ : ℝ) :
    poissonKernel q θ = 1 + 2 * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
  let z : ℂ := (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm_z : ‖z‖ = q := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_lt : ‖z‖ < 1 := hnorm_z.symm ▸ hq1
  have hgeom : HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hz_lt
  have hre : HasSum (fun n : ℕ => (z ^ n).re) ((1 - z)⁻¹).re :=
    Complex.reCLM.hasSum hgeom
  have hz_pow_re : ∀ n : ℕ, (z ^ n).re = q ^ n * Real.cos ((n : ℝ) * θ) := by
    intro n
    dsimp only [z]
    rw [complex_mul_exp_pow]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero]
    ring
  have hre_split : ((1 - z)⁻¹).re =
      1 + ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
    rw [← hre.tsum_eq, hre.summable.tsum_eq_zero_add]
    simp [hz_pow_re]
  have hz_re : z.re = q * Real.cos θ := by
    simpa [pow_one, one_mul] using hz_pow_re 1
  have hz_im : z.im = q * Real.sin θ := by
    have h1 := complex_mul_exp_pow q θ 1
    simp only [pow_one, Nat.cast_one, one_mul] at h1
    change ((q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = q * Real.sin θ
    rw [h1]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  have hnsq : Complex.normSq (1 - z) = 1 - 2 * q * Real.cos θ + q ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hz_re, hz_im]
    have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hinv_re : ((1 - z)⁻¹).re = (1 - q * Real.cos θ) / (1 - 2 * q * Real.cos θ + q ^ 2) := by
    rw [Complex.inv_re, Complex.sub_re, Complex.one_re, hz_re, hnsq]
  have hD0 : 1 - 2 * q * Real.cos θ + q ^ 2 ≠ 0 := ne_of_gt (poissonDenom_pos hq0 hq1 θ)
  unfold poissonKernel
  have halg : (1 - q ^ 2) / (1 - 2 * q * Real.cos θ + q ^ 2) + 1 =
      2 * ((1 - q * Real.cos θ) / (1 - 2 * q * Real.cos θ + q ^ 2)) := by
    apply mul_right_cancel₀ hD0
    have h1 : ((1 - q ^ 2) / (1 - 2 * q * Real.cos θ + q ^ 2) + 1) * (1 - 2 * q * Real.cos θ + q ^ 2) =
        (1 - q ^ 2) + (1 - 2 * q * Real.cos θ + q ^ 2) := by
      rw [add_mul, div_mul_cancel₀ _ hD0, one_mul]
    have h2 : (2 * ((1 - q * Real.cos θ) / (1 - 2 * q * Real.cos θ + q ^ 2))) *
        (1 - 2 * q * Real.cos θ + q ^ 2) = 2 * (1 - q * Real.cos θ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hD0]
    rw [h1, h2]; ring
  linarith [hinv_re, hre_split]

private lemma hasDerivAt_poissonKernel {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (θ : ℝ) :
    HasDerivAt (poissonKernel q)
      (-(1 - q ^ 2) * (2 * q * Real.sin θ) / (1 - 2 * q * Real.cos θ + q ^ 2) ^ 2) θ := by
  unfold poissonKernel
  have hD : HasDerivAt (fun t => 1 - 2 * q * Real.cos t + q ^ 2) (2 * q * Real.sin θ) θ := by
    have h1 := ((Real.hasDerivAt_cos θ).const_mul (2 * q))
    have h2 := ((hasDerivAt_const θ (1 : ℝ)).sub h1).add (hasDerivAt_const θ (q ^ 2))
    convert h2 using 1
    ring
  have hdiv := (hasDerivAt_const θ (1 - q ^ 2)).div hD (ne_of_gt (poissonDenom_pos hq0 hq1 θ))
  convert hdiv using 1
  ring

/-- Exact sine Fourier series of the derivative `P_q'(θ) = -2 ∑' m : ℕ, (m+1) q^{m+1} sin((m+1) θ)`. -/
lemma deriv_poissonKernel_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (θ : ℝ) :
    deriv (poissonKernel q) θ =
      -2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
  rw [(hasDerivAt_poissonKernel hq0 hq1 θ).deriv]
  let z : ℂ := (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm_z : ‖z‖ = q := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_lt : ‖z‖ < 1 := hnorm_z.symm ▸ hq1
  have hsum : HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℂ) * z ^ (m + 1)) (z / (1 - z) ^ 2) :=
    hasSum_nat_mul_pow_complex hz_lt
  have him : HasSum (fun m : ℕ => (((m + 1 : ℕ) : ℂ) * z ^ (m + 1)).im) (z / (1 - z) ^ 2).im :=
    Complex.imCLM.hasSum hsum
  have hz_term_im : ∀ m : ℕ,
      (((m + 1 : ℕ) : ℂ) * z ^ (m + 1)).im =
        ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
    intro m
    dsimp only [z]
    rw [complex_mul_exp_pow]
    have hcast : ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    ring
  have htsum_eq :
      ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) =
        (z / (1 - z) ^ 2).im := by
    rw [← him.tsum_eq]
    congr 1; funext m; exact (hz_term_im m).symm
  have hz_re : z.re = q * Real.cos θ := by
    have h1 := complex_mul_exp_pow q θ 1
    simp only [pow_one, Nat.cast_one, one_mul] at h1
    change ((q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = q * Real.cos θ
    rw [h1]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero]
    ring
  have hz_im : z.im = q * Real.sin θ := by
    have h1 := complex_mul_exp_pow q θ 1
    simp only [pow_one, Nat.cast_one, one_mul] at h1
    change ((q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = q * Real.sin θ
    rw [h1]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  have hnsq : Complex.normSq (1 - z) = 1 - 2 * q * Real.cos θ + q ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hz_re, hz_im]
    have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hdiv_im : (z / (1 - z) ^ 2).im =
      q * (1 - q ^ 2) * Real.sin θ / (1 - 2 * q * Real.cos θ + q ^ 2) ^ 2 := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im,
        map_pow Complex.normSq (1 - z) 2, hnsq]
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, hz_re, hz_im]
    have hsin2 : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hD0 : 1 - 2 * q * Real.cos θ + q ^ 2 ≠ 0 := ne_of_gt (poissonDenom_pos hq0 hq1 θ)
    apply mul_right_cancel₀ (pow_ne_zero 2 hD0)
    have hnum_eq :
        (q * Real.cos θ * (-((1 - q * Real.cos θ) * (0 - q * Real.sin θ) + (0 - q * Real.sin θ) * (1 - q * Real.cos θ)) /
            ((1 - 2 * q * Real.cos θ + q ^ 2) * (1 - 2 * q * Real.cos θ + q ^ 2))) +
          q * Real.sin θ * (((1 - q * Real.cos θ) * (1 - q * Real.cos θ) - (0 - q * Real.sin θ) * (0 - q * Real.sin θ)) /
            ((1 - 2 * q * Real.cos θ + q ^ 2) * (1 - 2 * q * Real.cos θ + q ^ 2)))) *
          (1 - 2 * q * Real.cos θ + q ^ 2) ^ 2 =
        q * Real.cos θ * (-((1 - q * Real.cos θ) * (0 - q * Real.sin θ) + (0 - q * Real.sin θ) * (1 - q * Real.cos θ))) +
          q * Real.sin θ * ((1 - q * Real.cos θ) * (1 - q * Real.cos θ) - (0 - q * Real.sin θ) * (0 - q * Real.sin θ)) := by
      have hsqD : (1 - 2 * q * Real.cos θ + q ^ 2) * (1 - 2 * q * Real.cos θ + q ^ 2) =
          (1 - 2 * q * Real.cos θ + q ^ 2) ^ 2 := (sq _).symm
      have hdiv1 : ∀ x y : ℝ,
          x * (y / (1 - 2 * q * Real.cos θ + q ^ 2) ^ 2) * (1 - 2 * q * Real.cos θ + q ^ 2) ^ 2 =
            x * y := fun x y => by
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hD0)]
      rw [hsqD, add_mul, hdiv1, hdiv1]
    have hrhs_eq :
        (q * (1 - q * q) * Real.sin θ / ((1 - 2 * q * Real.cos θ + q ^ 2) * (1 - 2 * q * Real.cos θ + q ^ 2))) *
          (1 - 2 * q * Real.cos θ + q ^ 2) ^ 2 = q * (1 - q * q) * Real.sin θ := by
      have hsqD : (1 - 2 * q * Real.cos θ + q ^ 2) * (1 - 2 * q * Real.cos θ + q ^ 2) =
          (1 - 2 * q * Real.cos θ + q ^ 2) ^ 2 := (sq _).symm
      rw [hsqD, div_mul_cancel₀ _ (pow_ne_zero 2 hD0)]
    have hsqq : q ^ 2 = q * q := sq q
    rw [hsqq] at hnum_eq hrhs_eq ⊢
    rw [hnum_eq, hrhs_eq]
    have hsc : Real.sin θ * Real.sin θ = 1 - Real.cos θ * Real.cos θ := by
      simpa [sq] using hsin2
    calc q * Real.cos θ * (-((1 - q * Real.cos θ) * (0 - q * Real.sin θ) + (0 - q * Real.sin θ) * (1 - q * Real.cos θ))) +
            q * Real.sin θ * ((1 - q * Real.cos θ) * (1 - q * Real.cos θ) - (0 - q * Real.sin θ) * (0 - q * Real.sin θ))
        = q * Real.sin θ * (1 - q * q * (Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ)) := by ring
      _ = q * Real.sin θ * (1 - q * q * 1) := by rw [hsc]; ring
      _ = q * (1 - q * q) * Real.sin θ := by ring
  rw [htsum_eq, hdiv_im]
  ring

private lemma hasDerivAt_deriv_poissonKernel {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (θ : ℝ) :
    HasDerivAt (deriv (poissonKernel q))
      (-(1 - q ^ 2) *
        (2 * q * Real.cos θ * (1 - 2 * q * Real.cos θ + q ^ 2) -
          2 * (2 * q * Real.sin θ) ^ 2) /
        (1 - 2 * q * Real.cos θ + q ^ 2) ^ 3) θ := by
  have hfun : deriv (poissonKernel q) =
      fun t => -(1 - q ^ 2) * (2 * q * Real.sin t) / (1 - 2 * q * Real.cos t + q ^ 2) ^ 2 :=
    funext fun t => (hasDerivAt_poissonKernel hq0 hq1 t).deriv
  rw [hfun]
  have hDpos : 0 < 1 - 2 * q * Real.cos θ + q ^ 2 := poissonDenom_pos hq0 hq1 θ
  have hD0 : 1 - 2 * q * Real.cos θ + q ^ 2 ≠ 0 := ne_of_gt hDpos
  have hnum : HasDerivAt (fun t => -(1 - q ^ 2) * (2 * q * Real.sin t))
      (-(1 - q ^ 2) * (2 * q * Real.cos θ)) θ :=
    ((Real.hasDerivAt_sin θ).const_mul (2 * q)).const_mul (-(1 - q ^ 2))
  have hD : HasDerivAt (fun t => 1 - 2 * q * Real.cos t + q ^ 2) (2 * q * Real.sin θ) θ := by
    have h1 := ((Real.hasDerivAt_cos θ).const_mul (2 * q))
    have h2 := ((hasDerivAt_const θ (1 : ℝ)).sub h1).add (hasDerivAt_const θ (q ^ 2))
    convert h2 using 1; ring
  have hD2 : HasDerivAt (fun t => (1 - 2 * q * Real.cos t + q ^ 2) ^ 2)
      (2 * (1 - 2 * q * Real.cos θ + q ^ 2) * (2 * q * Real.sin θ)) θ := by
    convert hD.pow 2 using 1; ring
  have hdiv := hnum.div hD2 (pow_ne_zero 2 hD0)
  convert hdiv using 1
  field_simp [hD0]
  ring

/-! ### Exact Integrals and Fourier Coefficients of `poissonKernel` and `poissonRadius` -/

private lemma summable_q_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : ℕ => q ^ (m + 1)) :=
  ((summable_geometric_of_lt_one hq0 hq1).mul_left q).congr fun m => (pow_succ' q m).symm

private lemma poissonKernel_continuous {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Continuous (poissonKernel q) := by
  unfold poissonKernel
  refine continuous_const.div ?_ (fun θ => ne_of_gt (poissonDenom_pos hq0 hq1 θ))
  exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const

private lemma integral_poissonKernel {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel q θ = 2 * Real.pi := by
  have hfun : (fun θ => poissonKernel q θ) = fun θ =>
      (1 : ℝ) + 2 * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) :=
    funext (poissonKernel_eq_tsum hq0 hq1)
  have htsum_cont : Continuous (fun θ => ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) := by
    refine continuous_tsum (fun m => continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      (summable_q_succ hq0 hq1) fun m θ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    calc q ^ (m + 1) * |Real.cos (((m + 1 : ℕ) : ℝ) * θ)|
        ≤ q ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hq0 _)
      _ = q ^ (m + 1) := mul_one _
  have hadd : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1 : ℝ) + 2 * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) =
      (∫ _θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        2 * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) :=
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul htsum_cont).intervalIntegrable _ _)
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel q θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1 : ℝ) + 2 * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) from
    intervalIntegral.integral_congr fun θ _ => congrFun hfun θ]
  rw [hadd, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      intervalIntegral.integral_const_mul]
  have hint_tsum :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
        ∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) :=
    intervalIntegral_tsum_of_bound
      (term := fun m θ => q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ))
      (B := fun m => q ^ (m + 1))
      (fun m => continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      (fun m => pow_nonneg hq0 _) (summable_q_succ hq0 hq1)
      (fun m θ _ => by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
        calc q ^ (m + 1) * |Real.cos (((m + 1 : ℕ) : ℝ) * θ)|
            ≤ q ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hq0 _)
          _ = q ^ (m + 1) := mul_one _)
  rw [hint_tsum]
  have hzero : ∀ m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) = 0 := by
    intro m
    rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul (m + 1) (by omega), mul_zero]
  simp_rw [hzero]
  simp

private lemma integral_poissonKernel_mul_cos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel q θ * Real.cos ((n : ℝ) * θ) =
      2 * Real.pi * q ^ n := by
  have heq : (fun θ => poissonKernel q θ * Real.cos ((n : ℝ) * θ)) = fun θ =>
      Real.cos ((n : ℝ) * θ) +
        2 * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos ((n : ℝ) * θ) := by
    funext θ
    rw [poissonKernel_eq_tsum hq0 hq1 θ, add_mul, one_mul, mul_assoc, ← tsum_mul_right]
  have hcont_c : Continuous (fun θ : ℝ => Real.cos ((n : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcont_s : Continuous (fun θ : ℝ =>
      ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) := by
    refine continuous_tsum (fun m => ((continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hcont_c))
      (summable_q_succ hq0 hq1) fun m θ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    have h1 := Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * θ)
    have h2 := Real.abs_cos_le_one ((n : ℝ) * θ)
    have hqnn : 0 ≤ q ^ (m + 1) := pow_nonneg hq0 _
    calc q ^ (m + 1) * |Real.cos (((m + 1 : ℕ) : ℝ) * θ)| * |Real.cos ((n : ℝ) * θ)|
        ≤ q ^ (m + 1) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hqnn) h2 (abs_nonneg _) (by positivity)
      _ = q ^ (m + 1) := by ring
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel q θ * Real.cos ((n : ℝ) * θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ((n : ℝ) * θ) +
          2 * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) from
    intervalIntegral.integral_congr fun θ _ => congrFun heq θ]
  have hi1 : IntervalIntegrable (fun θ => Real.cos ((n : ℝ) * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    hcont_c.intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ => 2 * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos ((n : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hcont_s).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, integral_cos_nat_mul n hn, zero_add,
      intervalIntegral.integral_const_mul]
  have hint_tsum := intervalIntegral_tsum_of_bound
    (term := fun m θ => q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos ((n : ℝ) * θ))
    (B := fun m => q ^ (m + 1))
    (fun m => (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hcont_c)
    (fun m => pow_nonneg hq0 _) (summable_q_succ hq0 hq1)
    (fun m θ _ => by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
      have h1 := Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * θ)
      have h2 := Real.abs_cos_le_one ((n : ℝ) * θ)
      have hqnn : 0 ≤ q ^ (m + 1) := pow_nonneg hq0 _
      calc q ^ (m + 1) * |Real.cos (((m + 1 : ℕ) : ℝ) * θ)| * |Real.cos ((n : ℝ) * θ)|
          ≤ q ^ (m + 1) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hqnn) h2 (abs_nonneg _) (by positivity)
        _ = q ^ (m + 1) := by ring)
  rw [hint_tsum]
  have hterm : ∀ m : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
        if m = n - 1 then Real.pi * q ^ n else 0 := by
    intro m
    have hrw : (fun θ => q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) =
        fun θ => q ^ (m + 1) * (Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) := by
      funext θ; ring
    rw [hrw, intervalIntegral.integral_const_mul, integral_cos_mul_cos (m + 1) n (by omega) hn]
    by_cases hmn : m = n - 1
    · have hmn' : m + 1 = n := by omega
      rw [hmn']
      simp only [hmn, ↓reduceIte]; ring
    · have hmn' : m + 1 ≠ n := by omega
      simp only [hmn, hmn', ↓reduceIte, mul_zero]
  simp_rw [hterm]
  rw [tsum_ite_eq (n - 1) (fun _ => Real.pi * q ^ n)]
  ring

private lemma integral_poissonKernel_mul_sin {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel q θ * Real.sin ((n : ℝ) * θ) = 0 := by
  have heq : (fun θ => poissonKernel q θ * Real.sin ((n : ℝ) * θ)) = fun θ =>
      Real.sin ((n : ℝ) * θ) +
        2 * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ) := by
    funext θ
    rw [poissonKernel_eq_tsum hq0 hq1 θ, add_mul, one_mul, mul_assoc, ← tsum_mul_right]
  have hcont_s : Continuous (fun θ : ℝ => Real.sin ((n : ℝ) * θ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcont_sum : Continuous (fun θ : ℝ =>
      ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) := by
    refine continuous_tsum (fun m => ((continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hcont_s))
      (summable_q_succ hq0 hq1) fun m θ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    have h1 := Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * θ)
    have h2 := Real.abs_sin_le_one ((n : ℝ) * θ)
    have hqnn : 0 ≤ q ^ (m + 1) := pow_nonneg hq0 _
    calc q ^ (m + 1) * |Real.cos (((m + 1 : ℕ) : ℝ) * θ)| * |Real.sin ((n : ℝ) * θ)|
        ≤ q ^ (m + 1) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hqnn) h2 (abs_nonneg _) (by positivity)
      _ = q ^ (m + 1) := by ring
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel q θ * Real.sin ((n : ℝ) * θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.sin ((n : ℝ) * θ) +
          2 * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) from
    intervalIntegral.integral_congr fun θ _ => congrFun heq θ]
  have hi1 : IntervalIntegrable (fun θ => Real.sin ((n : ℝ) * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    hcont_s.intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ => 2 * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hcont_sum).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, integral_sin_nat_mul n, zero_add,
      intervalIntegral.integral_const_mul]
  have hint_tsum := intervalIntegral_tsum_of_bound
    (term := fun m θ => q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ))
    (B := fun m => q ^ (m + 1))
    (fun m => (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hcont_s)
    (fun m => pow_nonneg hq0 _) (summable_q_succ hq0 hq1)
    (fun m θ _ => by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
      have h1 := Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * θ)
      have h2 := Real.abs_sin_le_one ((n : ℝ) * θ)
      have hqnn : 0 ≤ q ^ (m + 1) := pow_nonneg hq0 _
      calc q ^ (m + 1) * |Real.cos (((m + 1 : ℕ) : ℝ) * θ)| * |Real.sin ((n : ℝ) * θ)|
          ≤ q ^ (m + 1) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hqnn) h2 (abs_nonneg _) (by positivity)
        _ = q ^ (m + 1) := by ring)
  rw [hint_tsum]
  have hzero : ∀ m : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ) = 0 := by
    intro m
    have hrw : (fun θ => q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) =
        fun θ => q ^ (m + 1) * (Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) := by
      funext θ; ring
    rw [hrw, intervalIntegral.integral_const_mul, integral_cos_mul_sin (m + 1) n, mul_zero]
  simp_rw [hzero]
  simp

private lemma integral_poissonKernel_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (poissonKernel q θ) ^ 2 =
      2 * Real.pi * (1 + q ^ 2) / (1 - q ^ 2) := by
  have hP_le : ∀ θ, |poissonKernel q θ| ≤ (1 + q) / (1 - q) := by
    intro θ
    have hD : (1 - q) ^ 2 ≤ 1 - 2 * q * Real.cos θ + q ^ 2 := poissonDenom_ge hq0 θ
    have hDpos : 0 < 1 - 2 * q * Real.cos θ + q ^ 2 := poissonDenom_pos hq0 hq1 θ
    have h1q : 0 < 1 - q := by linarith
    have hnum : 0 ≤ 1 - q ^ 2 := by nlinarith
    unfold poissonKernel
    rw [abs_of_nonneg (div_nonneg hnum (le_of_lt hDpos)), div_le_div_iff₀ hDpos h1q]
    have : (1 - q ^ 2) * (1 - q) = (1 + q) * (1 - q) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hD (by linarith)
  have heq : (fun θ => (poissonKernel q θ) ^ 2) = fun θ =>
      poissonKernel q θ +
        2 * ∑' m : ℕ, q ^ (m + 1) * (poissonKernel q θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) := by
    funext θ
    rw [sq]
    nth_rw 2 [poissonKernel_eq_tsum hq0 hq1 θ]
    have hts : poissonKernel q θ * ∑' m : ℕ, q ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
        ∑' m : ℕ, q ^ (m + 1) * (poissonKernel q θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) := by
      rw [← tsum_mul_left]; congr 1; funext m; ring
    rw [mul_add, mul_one, mul_left_comm, hts]
  have hM : 0 ≤ (1 + q) / (1 - q) := div_nonneg (by linarith) (by linarith)
  have hBsum : Summable (fun m : ℕ => ((1 + q) / (1 - q)) * q ^ (m + 1)) :=
    (summable_q_succ hq0 hq1).mul_left _
  have hcont_sum : Continuous (fun θ : ℝ =>
      ∑' m : ℕ, q ^ (m + 1) * (poissonKernel q θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ))) := by
    refine continuous_tsum (fun m => continuous_const.mul
        ((poissonKernel_continuous hq0 hq1).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))) hBsum fun m θ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    have h1 := hP_le θ
    have h2 := Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * θ)
    have hqnn : 0 ≤ q ^ (m + 1) := pow_nonneg hq0 _
    calc q ^ (m + 1) * (|poissonKernel q θ| * |Real.cos (((m + 1 : ℕ) : ℝ) * θ)|)
        ≤ q ^ (m + 1) * (((1 + q) / (1 - q)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) hM) hqnn
      _ = ((1 + q) / (1 - q)) * q ^ (m + 1) := by ring
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), (poissonKernel q θ) ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (poissonKernel q θ +
          2 * ∑' m : ℕ, q ^ (m + 1) * (poissonKernel q θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ))) from
    intervalIntegral.integral_congr fun θ _ => congrFun heq θ]
  have hi1 : IntervalIntegrable (poissonKernel q) MeasureTheory.volume 0 (2 * Real.pi) :=
    (poissonKernel_continuous hq0 hq1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ => 2 * ∑' m : ℕ, q ^ (m + 1) * (poissonKernel q θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hcont_sum).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, integral_poissonKernel hq0 hq1,
      intervalIntegral.integral_const_mul]
  have hint_tsum := intervalIntegral_tsum_of_bound
    (term := fun m θ => q ^ (m + 1) * (poissonKernel q θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ)))
    (B := fun m => ((1 + q) / (1 - q)) * q ^ (m + 1))
    (fun m => continuous_const.mul ((poissonKernel_continuous hq0 hq1).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
    (fun m => mul_nonneg hM (pow_nonneg hq0 _)) hBsum
    (fun m θ _ => by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
      have h1 := hP_le θ
      have h2 := Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * θ)
      have hqnn : 0 ≤ q ^ (m + 1) := pow_nonneg hq0 _
      calc q ^ (m + 1) * (|poissonKernel q θ| * |Real.cos (((m + 1 : ℕ) : ℝ) * θ)|)
          ≤ q ^ (m + 1) * (((1 + q) / (1 - q)) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) hM) hqnn
        _ = ((1 + q) / (1 - q)) * q ^ (m + 1) := by ring)
  rw [hint_tsum]
  have hterm : ∀ m : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          q ^ (m + 1) * (poissonKernel q θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) =
        (2 * Real.pi * q ^ 2) * (q ^ 2) ^ m := by
    intro m
    rw [intervalIntegral.integral_const_mul, integral_poissonKernel_mul_cos hq0 hq1 (m + 1) (by omega)]
    rw [← pow_mul, pow_succ']
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) (by nlinarith)]
  have h1q2 : 1 - q ^ 2 ≠ 0 := by nlinarith
  field_simp [h1q2]
  ring

private lemma integral_deriv_poissonKernel_mul_sin {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (poissonKernel q) θ * Real.sin ((n : ℝ) * θ) =
      -2 * Real.pi * (n : ℝ) * q ^ n := by
  have heq : (fun θ => deriv (poissonKernel q) θ * Real.sin ((n : ℝ) * θ)) = fun θ =>
      -2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) *
        (Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) := by
    funext θ
    rw [deriv_poissonKernel_eq_tsum hq0 hq1 θ, mul_assoc, ← tsum_mul_right]
    congr 2; funext m; ring
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (poissonKernel q) θ * Real.sin ((n : ℝ) * θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (-2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) *
          (Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ))) from
    intervalIntegral.integral_congr fun θ _ => congrFun heq θ]
  rw [intervalIntegral.integral_const_mul]
  have hBsum : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * q ^ (m + 1)) :=
    (hasSum_nat_mul_pow (by rw [abs_of_nonneg hq0]; exact hq1)).summable
  have hcont_s : Continuous (fun θ : ℝ => Real.sin ((n : ℝ) * θ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hint_tsum := intervalIntegral_tsum_of_bound
    (term := fun m θ => ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) *
      (Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ)))
    (B := fun m => ((m + 1 : ℕ) : ℝ) * q ^ (m + 1))
    (fun m => continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hcont_s))
    (fun m => by positivity) hBsum
    (fun m θ _ => by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hq0 _)]
      have h1 := Real.abs_sin_le_one (((m + 1 : ℕ) : ℝ) * θ)
      have h2 := Real.abs_sin_le_one ((n : ℝ) * θ)
      have hnn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) := by positivity
      calc ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) * (|Real.sin (((m + 1 : ℕ) : ℝ) * θ)| * |Real.sin ((n : ℝ) * θ)|)
          ≤ ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) * (1 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) hnn
        _ = ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) := by ring)
  rw [hint_tsum]
  have hterm : ∀ m : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) *
            (Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) =
        if m = n - 1 then Real.pi * (n : ℝ) * q ^ n else 0 := by
    intro m
    rw [intervalIntegral.integral_const_mul, integral_sin_mul_sin (m + 1) n (by omega) hn]
    by_cases hmn : m = n - 1
    · have hmn' : m + 1 = n := by omega
      rw [hmn']
      simp only [hmn, ↓reduceIte]; ring
    · have hmn' : m + 1 ≠ n := by omega
      simp only [hmn, hmn', ↓reduceIte, mul_zero]
  simp_rw [hterm]
  rw [tsum_ite_eq (n - 1) (fun _ => Real.pi * (n : ℝ) * q ^ n)]
  ring

private lemma integral_deriv_poissonKernel_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonKernel q) θ) ^ 2 =
      4 * Real.pi * q ^ 2 * (1 + q ^ 2) / (1 - q ^ 2) ^ 3 := by
  have hP'_cont : Continuous (deriv (poissonKernel q)) := by
    have hfun : deriv (poissonKernel q) =
        fun t => -(1 - q ^ 2) * (2 * q * Real.sin t) / (1 - 2 * q * Real.cos t + q ^ 2) ^ 2 :=
      funext fun t => (hasDerivAt_poissonKernel hq0 hq1 t).deriv
    rw [hfun]
    refine (continuous_const.mul (continuous_const.mul Real.continuous_sin)).div
      (((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const).pow 2)
      (fun θ => pow_ne_zero 2 (ne_of_gt (poissonDenom_pos hq0 hq1 θ)))
  have h1q : 0 < 1 - q := by linarith
  have hP'_le : ∀ θ, |deriv (poissonKernel q) θ| ≤ 2 * q * (1 - q ^ 2) / (1 - q) ^ 4 := by
    intro θ
    rw [(hasDerivAt_poissonKernel hq0 hq1 θ).deriv]
    have hD : (1 - q) ^ 2 ≤ 1 - 2 * q * Real.cos θ + q ^ 2 := poissonDenom_ge hq0 θ
    have hDpos : 0 < 1 - 2 * q * Real.cos θ + q ^ 2 := poissonDenom_pos hq0 hq1 θ
    have hD2 : (1 - q) ^ 4 ≤ (1 - 2 * q * Real.cos θ + q ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg (1 - q)) hD 2
      linarith [show ((1 - q) ^ 2) ^ 2 = (1 - q) ^ 4 by ring]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hDpos), abs_mul, abs_neg,
        abs_of_nonneg (by nlinarith : 0 ≤ 1 - q ^ 2), abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ 2 * q)]
    rw [div_le_div_iff₀ (sq_pos_of_pos hDpos) (pow_pos h1q 4)]
    have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hnum_le : (1 - q ^ 2) * (2 * q * |Real.sin θ|) ≤ 2 * q * (1 - q ^ 2) := by
      have hnn : 0 ≤ (1 - q ^ 2) * (2 * q) := by nlinarith
      nlinarith
    exact mul_le_mul hnum_le hD2 (pow_nonneg (le_of_lt h1q) 4) (by nlinarith)
  set M : ℝ := 2 * q * (1 - q ^ 2) / (1 - q) ^ 4
  have hM_nn : 0 ≤ M := div_nonneg (by nlinarith) (pow_nonneg (le_of_lt h1q) 4)
  have heq : (fun θ => (deriv (poissonKernel q) θ) ^ 2) = fun θ =>
      -2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) *
        (deriv (poissonKernel q) θ * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) := by
    funext θ
    rw [sq, deriv_poissonKernel_eq_tsum hq0 hq1 θ, mul_left_comm, ← tsum_mul_left]
    congr 2; funext m; ring
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonKernel q) θ) ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (-2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) *
          (deriv (poissonKernel q) θ * Real.sin (((m + 1 : ℕ) : ℝ) * θ))) from
    intervalIntegral.integral_congr fun θ _ => congrFun heq θ]
  rw [intervalIntegral.integral_const_mul]
  have hBsum : Summable (fun m : ℕ => M * (((m + 1 : ℕ) : ℝ) * q ^ (m + 1))) :=
    (hasSum_nat_mul_pow (by rw [abs_of_nonneg hq0]; exact hq1)).summable.mul_left M
  have hint_tsum := intervalIntegral_tsum_of_bound
    (term := fun m θ => ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) *
      (deriv (poissonKernel q) θ * Real.sin (((m + 1 : ℕ) : ℝ) * θ)))
    (B := fun m => M * (((m + 1 : ℕ) : ℝ) * q ^ (m + 1)))
    (fun m => continuous_const.mul (hP'_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
    (fun m => by positivity) hBsum
    (fun m θ _ => by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hq0 _)]
      have h1 := hP'_le θ
      have h2 := Real.abs_sin_le_one (((m + 1 : ℕ) : ℝ) * θ)
      have hnn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) := by positivity
      calc ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) * (|deriv (poissonKernel q) θ| * |Real.sin (((m + 1 : ℕ) : ℝ) * θ)|)
          ≤ ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) * (M * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) hM_nn) hnn
        _ = M * (((m + 1 : ℕ) : ℝ) * q ^ (m + 1)) := by ring)
  rw [hint_tsum]
  have hterm : ∀ m : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) *
            (deriv (poissonKernel q) θ * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) =
        (-2 * Real.pi) * ((((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1)) := by
    intro m
    rw [intervalIntegral.integral_const_mul,
        integral_deriv_poissonKernel_mul_sin hq0 hq1 (m + 1) (by omega), ← pow_mul]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left,
      (hasSum_nat_sq_mul_pow (r := q ^ 2) (by rw [abs_of_nonneg (sq_nonneg q)]; nlinarith)).tsum_eq]
  ring

/-! ### Fourier Coefficients, Analyticity, and Modular Component Lemmas for `poissonRadius α` -/

lemma poissonRadius_contDiff_omega {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContDiff ℝ ω (poissonRadius α) := by
  unfold poissonRadius poissonKernel
  have hq0 : 0 ≤ 1 - α := by linarith
  have hq1 : 1 - α < 1 := by linarith
  have hdenom : ContDiff ℝ ω (fun θ : ℝ => 1 - 2 * (1 - α) * Real.cos θ + (1 - α) ^ 2) :=
    (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).add contDiff_const
  have hP : ContDiff ℝ ω (fun θ : ℝ =>
      (1 - (1 - α) ^ 2) / (1 - 2 * (1 - α) * Real.cos θ + (1 - α) ^ 2)) :=
    contDiff_const.div hdenom (fun θ => ne_of_gt (poissonDenom_pos hq0 hq1 θ))
  exact contDiff_const.sub (contDiff_const.mul hP)

lemma poissonRadius_periodic (α : ℝ) : Function.Periodic (poissonRadius α) (2 * Real.pi) := by
  intro θ
  unfold poissonRadius poissonKernel
  rw [Real.cos_add_two_pi]

private lemma fourierCos_poissonRadius {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (m : ℕ) (hm : 1 ≤ m) :
    fourierCos (poissonRadius α) m = -2 * α ^ ((7 : ℝ) / 2) * (1 - α) ^ m := by
  unfold fourierCos poissonRadius
  have hq0 : 0 ≤ 1 - α := by linarith
  have hq1 : 1 - α < 1 := by linarith
  have hsplit : (fun θ => (1 - α ^ ((7 : ℝ) / 2) * poissonKernel (1 - α) θ) * Real.cos ((m : ℝ) * θ)) =
      fun θ => Real.cos ((m : ℝ) * θ) -
        α ^ ((7 : ℝ) / 2) * (poissonKernel (1 - α) θ * Real.cos ((m : ℝ) * θ)) := by
    funext θ; ring
  rw [hsplit]
  have hc1 : IntervalIntegrable (fun θ => Real.cos ((m : ℝ) * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable
      (fun θ => α ^ ((7 : ℝ) / 2) * (poissonKernel (1 - α) θ * Real.cos ((m : ℝ) * θ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((poissonKernel_continuous hq0 hq1).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hc1 hc2, integral_cos_nat_mul m hm, zero_sub,
      intervalIntegral.integral_const_mul, integral_poissonKernel_mul_cos hq0 hq1 m hm]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

private lemma fourierSin_poissonRadius {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    fourierSin (poissonRadius α) m = 0 := by
  unfold fourierSin poissonRadius
  have hq0 : 0 ≤ 1 - α := by linarith
  have hq1 : 1 - α < 1 := by linarith
  have hsplit : (fun θ => (1 - α ^ ((7 : ℝ) / 2) * poissonKernel (1 - α) θ) * Real.sin ((m : ℝ) * θ)) =
      fun θ => Real.sin ((m : ℝ) * θ) -
        α ^ ((7 : ℝ) / 2) * (poissonKernel (1 - α) θ * Real.sin ((m : ℝ) * θ)) := by
    funext θ; ring
  rw [hsplit]
  have hc1 : IntervalIntegrable (fun θ => Real.sin ((m : ℝ) * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable
      (fun θ => α ^ ((7 : ℝ) / 2) * (poissonKernel (1 - α) θ * Real.sin ((m : ℝ) * θ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((poissonKernel_continuous hq0 hq1).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hc1 hc2, integral_sin_nat_mul m,
      intervalIntegral.integral_const_mul, integral_poissonKernel_mul_sin hq0 hq1 m]
  ring

private lemma dtnOp_poissonRadius_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    dtnOp (poissonRadius α) 0 =
      -2 * α ^ ((7 : ℝ) / 2) * ((1 - α) / α ^ 2 - Real.log (1 / α)) := by
  unfold dtnOp
  have hq_abs : |1 - α| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hterm : ∀ m : ℕ,
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
        (fourierCos (poissonRadius α) (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * 0) +
         fourierSin (poissonRadius α) (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * 0)) =
      (-2 * α ^ ((7 : ℝ) / 2)) *
        (((m + 1 : ℕ) : ℝ) * (1 - α) ^ (m + 1) - (1 - α) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
    intro m
    rw [fourierCos_poissonRadius hα0 hα1 (m + 1) (by omega),
        fourierSin_poissonRadius hα0 hα1 (m + 1)]
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm0]
  simp_rw [hterm]
  rw [tsum_mul_left]
  have h1 : HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * (1 - α) ^ (m + 1)) ((1 - α) / α ^ 2) := by
    simpa [show 1 - (1 - α) = α by ring] using hasSum_nat_mul_pow hq_abs
  have h2 : HasSum (fun m : ℕ => (1 - α) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (Real.log (1 / α)) := by
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hq_abs
    rw [show 1 - (1 - α) = α by ring] at hlog
    have hneg : -Real.log α = Real.log (1 / α) := by rw [one_div, Real.log_inv]
    rw [hneg] at hlog
    refine hlog.congr_fun fun m => ?_
    push_cast; rfl
  rw [(h1.sub h2).tsum_eq]

private lemma poissonRadius_pow72 {α : ℝ} (hα0 : 0 < α) :
    α ^ ((7 : ℝ) / 2) = α ^ 3 * Real.sqrt α := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast α 3, ← Real.rpow_add hα0]; norm_num

private lemma poissonRadius_pow92 {α : ℝ} (hα0 : 0 < α) :
    α ^ ((9 : ℝ) / 2) = α ^ 4 * Real.sqrt α := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast α 4, ← Real.rpow_add hα0]; norm_num

private lemma poissonRadius_pow72_sq {α : ℝ} (hα0 : 0 < α) :
    (α ^ ((7 : ℝ) / 2)) ^ 2 = α ^ 7 := by
  rw [poissonRadius_pow72 hα0, mul_pow, Real.sq_sqrt (le_of_lt hα0)]; ring

private lemma poissonKernel_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (θ : ℝ) :
    α / 2 ≤ poissonKernel (1 - α) θ ∧ poissonKernel (1 - α) θ ≤ 2 / α := by
  have hq0 : 0 ≤ 1 - α := by linarith
  have hq1 : 1 - α < 1 := by linarith
  have hDpos : 0 < 1 - 2 * (1 - α) * Real.cos θ + (1 - α) ^ 2 := poissonDenom_pos hq0 hq1 θ
  constructor
  · unfold poissonKernel
    rw [div_le_div_iff₀ (by norm_num) hDpos]
    have hDle : 1 - 2 * (1 - α) * Real.cos θ + (1 - α) ^ 2 ≤ (2 - α) ^ 2 := by
      have := poissonDenom_le hq0 θ; linarith [show 1 + (1 - α) = 2 - α by ring]
    have h1q2 : 1 - (1 - α) ^ 2 = α * (2 - α) := by ring
    rw [h1q2]
    have h2 : (2 - α) ^ 2 ≤ 2 * (2 - α) := by nlinarith
    have h3 : 1 - 2 * (1 - α) * Real.cos θ + (1 - α) ^ 2 ≤ 2 * (2 - α) := le_trans hDle h2
    nlinarith
  · unfold poissonKernel
    rw [div_le_div_iff₀ hDpos hα0]
    have hDge : α ^ 2 ≤ 1 - 2 * (1 - α) * Real.cos θ + (1 - α) ^ 2 := by
      simpa [show 1 - (1 - α) = α by ring] using poissonDenom_ge hq0 θ
    have h1q2 : 1 - (1 - α) ^ 2 ≤ 2 * α := by nlinarith
    nlinarith

private lemma poissonRadius_bounds {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2500) (θ : ℝ) :
    (1 / 2 : ℝ) < poissonRadius α θ ∧
    poissonRadius α θ ≤ 1 - (1 / 2 : ℝ) * α ^ ((9 : ℝ) / 2) := by
  have hα1 : α < 1 := by linarith
  have hP := poissonKernel_bounds hα0 hα1 θ
  have hsqrt_lt : Real.sqrt α < 1 / 50 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  unfold poissonRadius
  constructor
  · have h1 : α ^ ((7 : ℝ) / 2) * poissonKernel (1 - α) θ ≤ 2 * α ^ 2 * Real.sqrt α := by
      rw [poissonRadius_pow72 hα0]
      calc α ^ 3 * Real.sqrt α * poissonKernel (1 - α) θ
          ≤ α ^ 3 * Real.sqrt α * (2 / α) := mul_le_mul_of_nonneg_left hP.2 (by positivity)
        _ = 2 * α ^ 2 * Real.sqrt α := by field_simp [ne_of_gt hα0]
    have hα2 : α ^ 2 < 1 / 4 := by nlinarith
    have hsmall : 2 * α ^ 2 * Real.sqrt α < 1 / 2 := by nlinarith [Real.sqrt_nonneg α]
    linarith
  · have h1 : (1 / 2 : ℝ) * α ^ ((9 : ℝ) / 2) ≤ α ^ ((7 : ℝ) / 2) * poissonKernel (1 - α) θ := by
      rw [poissonRadius_pow72 hα0, poissonRadius_pow92 hα0]
      have hmul := mul_le_mul_of_nonneg_left hP.1 (show (0 : ℝ) ≤ α ^ 3 * Real.sqrt α by positivity)
      linarith
    linarith

private lemma deriv_poissonRadius_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (θ : ℝ) :
    deriv (poissonRadius α) θ = -α ^ ((7 : ℝ) / 2) * deriv (poissonKernel (1 - α)) θ := by
  have hq0 : 0 ≤ 1 - α := by linarith
  have hq1 : 1 - α < 1 := by linarith
  have hd : HasDerivAt (poissonRadius α)
      (-α ^ ((7 : ℝ) / 2) * (-(1 - (1 - α) ^ 2) * (2 * (1 - α) * Real.sin θ) /
        (1 - 2 * (1 - α) * Real.cos θ + (1 - α) ^ 2) ^ 2)) θ := by
    unfold poissonRadius
    have h1 := (hasDerivAt_poissonKernel hq0 hq1 θ).const_mul (α ^ ((7 : ℝ) / 2))
    have h2 := (hasDerivAt_const θ (1 : ℝ)).sub h1
    convert h2 using 1; ring
  rw [hd.deriv, (hasDerivAt_poissonKernel hq0 hq1 θ).deriv]

private lemma poissonRadius_strictly_convex {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2500) (θ : ℝ) :
    0 < polarCurvature (poissonRadius α) θ := by
  have hα1 : α < 1 := by linarith
  have hq0 : 0 ≤ 1 - α := by linarith
  have hq1 : 1 - α < 1 := by linarith
  have hsqrt_lt : Real.sqrt α < 1 / 50 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  unfold polarCurvature
  have hr_gt : (1 / 2 : ℝ) < poissonRadius α θ := (poissonRadius_bounds hα0 hα θ).1
  have hden : 0 < ((poissonRadius α θ) ^ 2 + (deriv (poissonRadius α) θ) ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  refine div_pos ?_ hden
  have hderiv2 : deriv (deriv (poissonRadius α)) θ =
      -α ^ ((7 : ℝ) / 2) * deriv (deriv (poissonKernel (1 - α))) θ := by
    have hfun : deriv (poissonRadius α) =
        fun t => -α ^ ((7 : ℝ) / 2) * deriv (poissonKernel (1 - α)) t :=
      funext (deriv_poissonRadius_eq hα0 hα1)
    rw [hfun]
    have hd := (hasDerivAt_deriv_poissonKernel hq0 hq1 θ).const_mul (-α ^ ((7 : ℝ) / 2))
    rw [hd.deriv, (hasDerivAt_deriv_poissonKernel hq0 hq1 θ).deriv]
  set D : ℝ := 1 - 2 * (1 - α) * Real.cos θ + (1 - α) ^ 2
  have hD_ge : α ^ 2 ≤ D := by
    simpa [D, show 1 - (1 - α) = α by ring] using poissonDenom_ge hq0 θ
  have hD_pos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hα0) hD_ge
  have hsin_sq : 4 * (1 - α) ^ 2 * (Real.sin θ) ^ 2 ≤ 4 * D := by
    have hsc : (Real.sin θ) ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hc1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    have hc2 : 1 + Real.cos θ ≤ 2 := by linarith [Real.cos_le_one θ]
    have hD_eq : D = α ^ 2 + 2 * (1 - α) * (1 - Real.cos θ) := by dsimp only [D]; ring
    rw [hsc]; nlinarith [sq_nonneg α]
  have hP2_abs : |deriv (deriv (poissonKernel (1 - α))) θ| ≤ 20 / α ^ 3 := by
    rw [(hasDerivAt_deriv_poissonKernel hq0 hq1 θ).deriv]
    change |-(1 - (1 - α) ^ 2) * (2 * (1 - α) * Real.cos θ * D - 2 * (2 * (1 - α) * Real.sin θ) ^ 2) / D ^ 3| ≤ 20 / α ^ 3
    rw [abs_div, abs_of_pos (pow_pos hD_pos 3), abs_mul, abs_neg,
        abs_of_nonneg (by nlinarith : 0 ≤ 1 - (1 - α) ^ 2)]
    have hmid : |2 * (1 - α) * Real.cos θ * D - 2 * (2 * (1 - α) * Real.sin θ) ^ 2| ≤ 10 * D := by
      have h1 : |2 * (1 - α) * Real.cos θ * D| ≤ 2 * D := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * (1 - α)), abs_of_pos hD_pos]
        have hc := Real.abs_cos_le_one θ
        have h2a : 2 * (1 - α) * |Real.cos θ| ≤ 2 := by nlinarith [abs_nonneg (Real.cos θ)]
        exact mul_le_mul_of_nonneg_right h2a (le_of_lt hD_pos)
      have h2 : 0 ≤ 2 * (2 * (1 - α) * Real.sin θ) ^ 2 ∧
          2 * (2 * (1 - α) * Real.sin θ) ^ 2 ≤ 8 * D := by
        constructor
        · positivity
        · have : (2 * (1 - α) * Real.sin θ) ^ 2 = 4 * (1 - α) ^ 2 * (Real.sin θ) ^ 2 := by ring
          linarith
      have h1' := abs_le.mp h1
      rw [abs_le]; constructor <;> linarith
    have h1q2 : 1 - (1 - α) ^ 2 ≤ 2 * α := by nlinarith
    have hnum : (1 - (1 - α) ^ 2) *
        |2 * (1 - α) * Real.cos θ * D - 2 * (2 * (1 - α) * Real.sin θ) ^ 2| ≤ 20 * α * D := by
      have := mul_le_mul h1q2 hmid (abs_nonneg _) (by linarith)
      linarith
    rw [div_le_div_iff₀ (pow_pos hD_pos 3) (pow_pos hα0 3)]
    have hD2 : α ^ 4 ≤ D ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg α) hD_ge 2
      linarith [show (α ^ 2) ^ 2 = α ^ 4 by ring]
    calc (1 - (1 - α) ^ 2) *
            |2 * (1 - α) * Real.cos θ * D - 2 * (2 * (1 - α) * Real.sin θ) ^ 2| * α ^ 3
        ≤ (20 * α * D) * α ^ 3 := mul_le_mul_of_nonneg_right hnum (pow_nonneg (le_of_lt hα0) 3)
      _ = 20 * D * α ^ 4 := by ring
      _ ≤ 20 * D * D ^ 2 := mul_le_mul_of_nonneg_left hD2 (by positivity)
      _ = 20 * D ^ 3 := by ring
  have hr2_abs : |deriv (deriv (poissonRadius α)) θ| < 1 / 2 := by
    rw [hderiv2, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hα0 _), poissonRadius_pow72 hα0]
    calc α ^ 3 * Real.sqrt α * |deriv (deriv (poissonKernel (1 - α))) θ|
        ≤ α ^ 3 * Real.sqrt α * (20 / α ^ 3) := mul_le_mul_of_nonneg_left hP2_abs (by positivity)
      _ = 20 * Real.sqrt α := by field_simp [ne_of_gt hα0]
      _ < 1 / 2 := by linarith
  have hr2_hi := (abs_lt.mp hr2_abs).2
  nlinarith [sq_nonneg (deriv (poissonRadius α) θ)]

private lemma poissonRadius_area_est {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2500) :
    polarArea (poissonRadius α) < Real.pi ∧
    |polarArea (poissonRadius α) - (Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2))| ≤
      2 * Real.pi * α ^ 6 := by
  have hα1 : α < 1 := by linarith
  have hq0 : 0 ≤ 1 - α := by linarith
  have hq1 : 1 - α < 1 := by linarith
  have harea_eq : polarArea (poissonRadius α) =
      Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) +
        Real.pi * α ^ 7 * (1 + (1 - α) ^ 2) / (1 - (1 - α) ^ 2) := by
    unfold polarArea poissonRadius
    have hsq : (fun θ => (1 - α ^ ((7 : ℝ) / 2) * poissonKernel (1 - α) θ) ^ 2) = fun θ =>
        (1 : ℝ) + (-2 * α ^ ((7 : ℝ) / 2)) * poissonKernel (1 - α) θ +
          α ^ 7 * (poissonKernel (1 - α) θ) ^ 2 := by
      funext θ
      have h7 := poissonRadius_pow72_sq hα0
      nlinarith [h7]
    rw [hsq]
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => (-2 * α ^ ((7 : ℝ) / 2)) * poissonKernel (1 - α) θ)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (poissonKernel_continuous hq0 hq1)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ => α ^ 7 * (poissonKernel (1 - α) θ) ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((poissonKernel_continuous hq0 hq1).pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_poissonKernel hq0 hq1, integral_poissonKernel_sq hq0 hq1]
    ring
  have herr : |polarArea (poissonRadius α) - (Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2))| ≤
      2 * Real.pi * α ^ 6 := by
    rw [harea_eq]
    have hsub : Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) +
          Real.pi * α ^ 7 * (1 + (1 - α) ^ 2) / (1 - (1 - α) ^ 2) -
          (Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2)) =
        Real.pi * α ^ 7 * (1 + (1 - α) ^ 2) / (1 - (1 - α) ^ 2) := by ring
    rw [hsub]
    have h1q2_ge : α ≤ 1 - (1 - α) ^ 2 := by nlinarith
    have h1q2_pos : 0 < 1 - (1 - α) ^ 2 := by linarith
    have hpos_t : 0 ≤ Real.pi * α ^ 7 * (1 + (1 - α) ^ 2) / (1 - (1 - α) ^ 2) := by positivity
    rw [abs_of_nonneg hpos_t, div_le_iff₀ h1q2_pos]
    have h1q2_hi : 1 + (1 - α) ^ 2 ≤ 2 := by nlinarith
    calc Real.pi * α ^ 7 * (1 + (1 - α) ^ 2)
        ≤ Real.pi * α ^ 7 * 2 := mul_le_mul_of_nonneg_left h1q2_hi (by positivity)
      _ = 2 * Real.pi * α ^ 6 * α := by ring
      _ ≤ 2 * Real.pi * α ^ 6 * (1 - (1 - α) ^ 2) := mul_le_mul_of_nonneg_left h1q2_ge (by positivity)
  refine ⟨?_, herr⟩
  have h1 := (abs_le.mp herr).2
  have hsqrt_sq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt (le_of_lt hα0)
  have hlt : 2 * Real.pi * α ^ 6 < 2 * Real.pi * α ^ ((7 : ℝ) / 2) := by
    rw [poissonRadius_pow72 hα0]
    have hα3_lt : α ^ 3 < Real.sqrt α := by
      have hα_lt : α < Real.sqrt α := by
        have hsqrt_lt : Real.sqrt α < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
        nlinarith [Real.sqrt_pos.mpr hα0]
      have hα2_le : α ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg (le_of_lt hα0) 2]
    have hpi : 0 < Real.pi := Real.pi_pos
    calc 2 * Real.pi * α ^ 6 = (2 * Real.pi * α ^ 3) * α ^ 3 := by ring
      _ < (2 * Real.pi * α ^ 3) * Real.sqrt α := mul_lt_mul_of_pos_left hα3_lt (by positivity)
      _ = 2 * Real.pi * (α ^ 3 * Real.sqrt α) := by ring
  linarith

private lemma poissonRadius_deriv_sq_int {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2500) :
    (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2 =
      2 * Real.pi * α ^ 4 * ((1 - α) ^ 2 * (1 + (1 - α) ^ 2) / (2 - α) ^ 3) ∧
    |(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2) -
      (Real.pi / 2) * α ^ 4| ≤ 2 * Real.pi * α ^ 5 := by
  have hα1 : α < 1 := by linarith
  have hq0 : 0 ≤ 1 - α := by linarith
  have hq1 : 1 - α < 1 := by linarith
  have hint : (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2 =
      2 * Real.pi * α ^ 4 * ((1 - α) ^ 2 * (1 + (1 - α) ^ 2) / (2 - α) ^ 3) := by
    have hrew : (fun θ => (deriv (poissonRadius α) θ) ^ 2) =
        fun θ => α ^ 7 * (deriv (poissonKernel (1 - α)) θ) ^ 2 := by
      funext θ; rw [deriv_poissonRadius_eq hα0 hα1 θ, mul_pow, neg_sq, poissonRadius_pow72_sq hα0]
    rw [hrew, intervalIntegral.integral_const_mul, integral_deriv_poissonKernel_sq hq0 hq1]
    have h1q2 : 1 - (1 - α) ^ 2 = α * (2 - α) := by ring
    rw [h1q2]
    have hαne : α ≠ 0 := ne_of_gt hα0
    have h2αne : 2 - α ≠ 0 := by linarith
    field_simp [hαne, h2αne]
    ring
  refine ⟨hint, ?_⟩
  rw [hint]
  have h2α : 0 < 2 - α := by linarith
  have hfact : 2 * Real.pi * α ^ 4 * ((1 - α) ^ 2 * (1 + (1 - α) ^ 2) / (2 - α) ^ 3) -
      (Real.pi / 2) * α ^ 4 =
      (Real.pi / 2) * α ^ 5 * ((-12 + 22 * α - 15 * α ^ 2 + 4 * α ^ 3) / (2 - α) ^ 3) := by
    field_simp [ne_of_gt h2α]
    ring
  rw [hfact, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (Real.pi / 2) * α ^ 5),
      abs_of_pos (pow_pos h2α 3)]
  have hnum_le : |-12 + 22 * α - 15 * α ^ 2 + 4 * α ^ 3| ≤ 16 := by
    have hα2 : 0 ≤ α ^ 2 ∧ α ^ 2 ≤ α := ⟨sq_nonneg α, by nlinarith⟩
    have hα3 : 0 ≤ α ^ 3 ∧ α ^ 3 ≤ α := ⟨pow_nonneg (le_of_lt hα0) 3, by nlinarith⟩
    rw [abs_le]; constructor <;> linarith
  have hden_ge : (4 : ℝ) ≤ (2 - α) ^ 3 := by
    calc (4 : ℝ) ≤ (19 / 10 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 - α) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hfrac_le : |-12 + 22 * α - 15 * α ^ 2 + 4 * α ^ 3| / (2 - α) ^ 3 ≤ 4 := by
    rw [div_le_iff₀ (pow_pos h2α 3)]; linarith
  calc (Real.pi / 2) * α ^ 5 * (|-12 + 22 * α - 15 * α ^ 2 + 4 * α ^ 3| / (2 - α) ^ 3)
      ≤ (Real.pi / 2) * α ^ 5 * 4 := mul_le_mul_of_nonneg_left hfrac_le (by positivity)
    _ = 2 * Real.pi * α ^ 5 := by ring

private lemma poissonRadius_perim_est {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2500) :
    polarPerim (poissonRadius α) < 2 * Real.pi ∧
    |polarPerim (poissonRadius α) -
      (2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4)| ≤
    10 * Real.pi * α ^ 5 := by
  have hα1 : α < 1 := by linarith
  have hq0 : 0 ≤ 1 - α := by linarith
  have hq1 : 1 - α < 1 := by linarith
  have hsqrt_lt : Real.sqrt α < 1 / 50 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hr'_sq_pt : ∀ θ, (deriv (poissonRadius α) θ) ^ 2 ≤ 16 * α ^ 3 := by
    intro θ
    rw [deriv_poissonRadius_eq hα0 hα1 θ, mul_pow, neg_sq, poissonRadius_pow72_sq hα0,
        (hasDerivAt_poissonKernel hq0 hq1 θ).deriv]
    set D : ℝ := 1 - 2 * (1 - α) * Real.cos θ + (1 - α) ^ 2
    have hD_ge : α ^ 2 ≤ D := by
      simpa [D, show 1 - (1 - α) = α by ring] using poissonDenom_ge hq0 θ
    have hD_pos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hα0) hD_ge
    have hsin_sq : 4 * (1 - α) ^ 2 * (Real.sin θ) ^ 2 ≤ 4 * D := by
      have hsc : (Real.sin θ) ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
        linarith [Real.sin_sq_add_cos_sq θ]
      have hc1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      have hc2 : 1 + Real.cos θ ≤ 2 := by linarith [Real.cos_le_one θ]
      have hD_eq : D = α ^ 2 + 2 * (1 - α) * (1 - Real.cos θ) := by dsimp only [D]; ring
      rw [hsc]; nlinarith [sq_nonneg α]
    have h1q2 : (1 - (1 - α) ^ 2) ^ 2 ≤ 4 * α ^ 2 := by
      have h1 : 1 - (1 - α) ^ 2 = α * (2 - α) := by ring
      rw [h1, mul_pow]
      have h2 : (2 - α) ^ 2 ≤ 4 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg α)]
    change α ^ 7 * (-(1 - (1 - α) ^ 2) * (2 * (1 - α) * Real.sin θ) / D ^ 2) ^ 2 ≤ 16 * α ^ 3
    have hrew : α ^ 7 * (-(1 - (1 - α) ^ 2) * (2 * (1 - α) * Real.sin θ) / D ^ 2) ^ 2 =
        α ^ 7 * (1 - (1 - α) ^ 2) ^ 2 * (4 * (1 - α) ^ 2 * (Real.sin θ) ^ 2) / D ^ 4 := by
      rw [div_pow, ← pow_mul]; ring
    rw [hrew, div_le_iff₀ (pow_pos hD_pos 4)]
    have hD3 : α ^ 6 ≤ D ^ 3 := by
      have := pow_le_pow_left₀ (sq_nonneg α) hD_ge 3
      linarith [show (α ^ 2) ^ 3 = α ^ 6 by ring]
    calc α ^ 7 * (1 - (1 - α) ^ 2) ^ 2 * (4 * (1 - α) ^ 2 * (Real.sin θ) ^ 2)
        ≤ α ^ 7 * (1 - (1 - α) ^ 2) ^ 2 * (4 * D) :=
          mul_le_mul_of_nonneg_left hsin_sq (by positivity)
      _ ≤ α ^ 7 * (4 * α ^ 2) * (4 * D) := by
          have := mul_le_mul_of_nonneg_left h1q2 (pow_nonneg (le_of_lt hα0) 7)
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 16 * α ^ 3 * (α ^ 6 * D) := by ring
      _ ≤ 16 * α ^ 3 * (D ^ 3 * D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD3 (le_of_lt hD_pos)) (by positivity)
      _ = 16 * α ^ 3 * D ^ 4 := by ring
  have hperim_pt : ∀ θ,
      |Real.sqrt ((poissonRadius α θ) ^ 2 + (deriv (poissonRadius α) θ) ^ 2) -
        (poissonRadius α θ + (1 / 2 : ℝ) * (deriv (poissonRadius α) θ) ^ 2)| ≤
      (16 * α ^ 3 + 2 * α ^ 2 * Real.sqrt α) * (deriv (poissonRadius α) θ) ^ 2 := by
    intro θ
    set r : ℝ := poissonRadius α θ
    set rp : ℝ := deriv (poissonRadius α) θ
    have hr_b := poissonRadius_bounds hα0 hα θ
    have hr_gt : (1 / 2 : ℝ) < r := hr_b.1
    have hr_lt1 : r < 1 := by linarith [hr_b.2, Real.rpow_pos_of_pos hα0 ((9 : ℝ) / 2)]
    have h1mr : 1 - r ≤ 2 * α ^ 2 * Real.sqrt α := by
      dsimp only [r, poissonRadius]
      rw [show 1 - (1 - α ^ ((7 : ℝ) / 2) * poissonKernel (1 - α) θ) =
        α ^ ((7 : ℝ) / 2) * poissonKernel (1 - α) θ by ring, poissonRadius_pow72 hα0]
      calc α ^ 3 * Real.sqrt α * poissonKernel (1 - α) θ
          ≤ α ^ 3 * Real.sqrt α * (2 / α) :=
            mul_le_mul_of_nonneg_left (poissonKernel_bounds hα0 hα1 θ).2 (by positivity)
        _ = 2 * α ^ 2 * Real.sqrt α := by field_simp [ne_of_gt hα0]
    have hpart1 : |Real.sqrt (r ^ 2 + rp ^ 2) - (r + rp ^ 2 / (2 * r))| ≤ 16 * α ^ 3 * rp ^ 2 := by
      have hA_pos : 0 < Real.sqrt (r ^ 2 + rp ^ 2) + (r + rp ^ 2 / (2 * r)) := by positivity
      have hA_ge : 1 ≤ Real.sqrt (r ^ 2 + rp ^ 2) + (r + rp ^ 2 / (2 * r)) := by
        have hs : r ≤ Real.sqrt (r ^ 2 + rp ^ 2) := by
          calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq (by linarith)).symm
            _ ≤ Real.sqrt (r ^ 2 + rp ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        have hnn : 0 ≤ rp ^ 2 / (2 * r) := by positivity
        linarith
      have hdiff_sq : (r + rp ^ 2 / (2 * r)) ^ 2 - (Real.sqrt (r ^ 2 + rp ^ 2)) ^ 2 =
          rp ^ 4 / (4 * r ^ 2) := by
        rw [Real.sq_sqrt (by positivity)]
        field_simp [ne_of_gt (by linarith : 0 < r)]; ring
      have habs : |Real.sqrt (r ^ 2 + rp ^ 2) - (r + rp ^ 2 / (2 * r))| =
          rp ^ 4 / (4 * r ^ 2) / (Real.sqrt (r ^ 2 + rp ^ 2) + (r + rp ^ 2 / (2 * r))) := by
        have hmul : ((r + rp ^ 2 / (2 * r)) - Real.sqrt (r ^ 2 + rp ^ 2)) *
            (Real.sqrt (r ^ 2 + rp ^ 2) + (r + rp ^ 2 / (2 * r))) = rp ^ 4 / (4 * r ^ 2) := by
          nlinarith [hdiff_sq]
        have hle0 : Real.sqrt (r ^ 2 + rp ^ 2) ≤ r + rp ^ 2 / (2 * r) := by
          have : 0 ≤ rp ^ 4 / (4 * r ^ 2) := by positivity
          nlinarith
        rw [abs_of_nonpos (by linarith), neg_sub, eq_div_iff (ne_of_gt hA_pos)]
        exact hmul
      rw [habs]
      have hr2_ge : (1 : ℝ) ≤ 4 * r ^ 2 := by nlinarith
      have hrp4 : rp ^ 4 ≤ 16 * α ^ 3 * rp ^ 2 := by
        have hpt : rp ^ 2 ≤ 16 * α ^ 3 := hr'_sq_pt θ
        calc rp ^ 4 = rp ^ 2 * rp ^ 2 := by ring
          _ ≤ (16 * α ^ 3) * rp ^ 2 := mul_le_mul_of_nonneg_right hpt (sq_nonneg rp)
      calc rp ^ 4 / (4 * r ^ 2) / (Real.sqrt (r ^ 2 + rp ^ 2) + (r + rp ^ 2 / (2 * r)))
          ≤ rp ^ 4 / (4 * r ^ 2) := div_le_self (by positivity) hA_ge
        _ ≤ rp ^ 4 / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hr2_ge
        _ = rp ^ 4 := div_one _
        _ ≤ 16 * α ^ 3 * rp ^ 2 := hrp4
    have hpart2 : |rp ^ 2 / (2 * r) - (1 / 2 : ℝ) * rp ^ 2| ≤ 2 * α ^ 2 * Real.sqrt α * rp ^ 2 := by
      have heq : rp ^ 2 / (2 * r) - (1 / 2 : ℝ) * rp ^ 2 = rp ^ 2 * ((1 - r) / (2 * r)) := by
        field_simp [ne_of_gt (by linarith : 0 < r)]
      rw [heq, abs_of_nonneg (mul_nonneg (sq_nonneg rp) (div_nonneg (by linarith) (by linarith)))]
      have hfrac : (1 - r) / (2 * r) ≤ 1 - r := div_le_self (by linarith) (by linarith)
      calc rp ^ 2 * ((1 - r) / (2 * r)) ≤ rp ^ 2 * (1 - r) :=
            mul_le_mul_of_nonneg_left hfrac (sq_nonneg rp)
        _ ≤ rp ^ 2 * (2 * α ^ 2 * Real.sqrt α) := mul_le_mul_of_nonneg_left h1mr (sq_nonneg rp)
        _ = 2 * α ^ 2 * Real.sqrt α * rp ^ 2 := by ring
    calc |Real.sqrt (r ^ 2 + rp ^ 2) - (r + (1 / 2 : ℝ) * rp ^ 2)|
        = |(Real.sqrt (r ^ 2 + rp ^ 2) - (r + rp ^ 2 / (2 * r))) +
            (rp ^ 2 / (2 * r) - (1 / 2 : ℝ) * rp ^ 2)| := by ring_nf
      _ ≤ |Real.sqrt (r ^ 2 + rp ^ 2) - (r + rp ^ 2 / (2 * r))| +
            |rp ^ 2 / (2 * r) - (1 / 2 : ℝ) * rp ^ 2| := abs_add_le _ _
      _ ≤ 16 * α ^ 3 * rp ^ 2 + 2 * α ^ 2 * Real.sqrt α * rp ^ 2 := add_le_add hpart1 hpart2
      _ = (16 * α ^ 3 + 2 * α ^ 2 * Real.sqrt α) * rp ^ 2 := by ring
  have hr_cont : Continuous (poissonRadius α) := (poissonRadius_contDiff_omega hα0 hα1).continuous
  have hr'_cont : Continuous (deriv (poissonRadius α)) := by
    have hfun : deriv (poissonRadius α) =
        fun t => -α ^ ((7 : ℝ) / 2) * (-(1 - (1 - α) ^ 2) * (2 * (1 - α) * Real.sin t) /
          (1 - 2 * (1 - α) * Real.cos t + (1 - α) ^ 2) ^ 2) := by
      funext t; rw [deriv_poissonRadius_eq hα0 hα1 t, (hasDerivAt_poissonKernel hq0 hq1 t).deriv]
    rw [hfun]
    refine continuous_const.mul ((continuous_const.mul (continuous_const.mul Real.continuous_sin)).div
      (((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const).pow 2)
      (fun θ => pow_ne_zero 2 (ne_of_gt (poissonDenom_pos hq0 hq1 θ))))
  have hint_r : ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonRadius α θ =
      2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) := by
    unfold poissonRadius
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ => α ^ ((7 : ℝ) / 2) * poissonKernel (1 - α) θ)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (poissonKernel_continuous hq0 hq1)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
        intervalIntegral.integral_const_mul, integral_poissonKernel hq0 hq1]
    ring
  have hr'_sq_approx := (poissonRadius_deriv_sq_int hα0 hα).2
  have hcont_ds : Continuous (fun θ =>
      Real.sqrt ((poissonRadius α θ) ^ 2 + (deriv (poissonRadius α) θ) ^ 2)) :=
    Real.continuous_sqrt.comp ((hr_cont.pow 2).add (hr'_cont.pow 2))
  have hcont_lin : Continuous (fun θ =>
      poissonRadius α θ + (1 / 2 : ℝ) * (deriv (poissonRadius α) θ) ^ 2) :=
    hr_cont.add (continuous_const.mul (hr'_cont.pow 2))
  have hdiff_int :
      |polarPerim (poissonRadius α) -
        ((2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2)) +
          (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2)| ≤
      (16 * α ^ 3 + 2 * α ^ 2 * Real.sqrt α) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2 := by
    unfold polarPerim
    have hlin_int :
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (poissonRadius α θ + (1 / 2 : ℝ) * (deriv (poissonRadius α) θ) ^ 2) =
          (2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2)) +
            (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2 := by
      have hi1 : IntervalIntegrable (fun θ => poissonRadius α θ) MeasureTheory.volume 0 (2 * Real.pi) :=
        hr_cont.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * (deriv (poissonRadius α) θ) ^ 2)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul (hr'_cont.pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, hint_r, intervalIntegral.integral_const_mul]
    rw [← hlin_int, ← intervalIntegral.integral_sub (hcont_ds.intervalIntegrable _ _)
          (hcont_lin.intervalIntegrable _ _)]
    have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi),
            (Real.sqrt ((poissonRadius α θ) ^ 2 + (deriv (poissonRadius α) θ) ^ 2) -
              (poissonRadius α θ + (1 / 2 : ℝ) * (deriv (poissonRadius α) θ) ^ 2))|
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            |Real.sqrt ((poissonRadius α θ) ^ 2 + (deriv (poissonRadius α) θ) ^ 2) -
              (poissonRadius α θ + (1 / 2 : ℝ) * (deriv (poissonRadius α) θ) ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (16 * α ^ 3 + 2 * α ^ 2 * Real.sqrt α) * (deriv (poissonRadius α) θ) ^ 2 :=
          intervalIntegral.integral_mono_on hle
            ((hcont_ds.sub hcont_lin).abs.intervalIntegrable _ _)
            ((continuous_const.mul (hr'_cont.pow 2)).intervalIntegrable _ _)
            fun θ _ => hperim_pt θ
      _ = (16 * α ^ 3 + 2 * α ^ 2 * Real.sqrt α) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2 :=
          intervalIntegral.integral_const_mul _ _
  have hint_r'_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2 ≤
      5 * Real.pi * α ^ 4 := by
    have h1 := (abs_le.mp hr'_sq_approx).2
    have hα5 : α ^ 5 ≤ α ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt hα0) 4]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [pow_nonneg (le_of_lt hα0) 4]
  have hcoeff_le : 16 * α ^ 3 + 2 * α ^ 2 * Real.sqrt α ≤ α := by
    have hα2 : α ^ 2 ≤ α / 2500 := by nlinarith
    have hα3 : α ^ 3 ≤ α / 2500 := by nlinarith [pow_nonneg (le_of_lt hα0) 2]
    nlinarith [Real.sqrt_nonneg α]
  have hrem_le : (16 * α ^ 3 + 2 * α ^ 2 * Real.sqrt α) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2 ≤ 5 * Real.pi * α ^ 5 := by
    have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun θ _ => sq_nonneg _
    have h1 := mul_le_mul hcoeff_le hint_r'_le hint_nn (le_of_lt hα0)
    linarith
  have hperim_err :
      |polarPerim (poissonRadius α) -
        (2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4)| ≤
      10 * Real.pi * α ^ 5 := by
    set I : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2
    have hsp : polarPerim (poissonRadius α) -
          (2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4) =
        (polarPerim (poissonRadius α) -
          ((2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2)) + (1 / 2 : ℝ) * I)) +
        ((1 / 2 : ℝ) * I - (Real.pi / 2) * α ^ 4) := by ring
    rw [hsp]
    calc |(polarPerim (poissonRadius α) -
              ((2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2)) + (1 / 2 : ℝ) * I)) +
            ((1 / 2 : ℝ) * I - (Real.pi / 2) * α ^ 4)|
        ≤ |polarPerim (poissonRadius α) -
              ((2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2)) + (1 / 2 : ℝ) * I)| +
            |(1 / 2 : ℝ) * I - (Real.pi / 2) * α ^ 4| := abs_add_le _ _
      _ ≤ 5 * Real.pi * α ^ 5 + 2 * Real.pi * α ^ 5 := add_le_add (le_trans hdiff_int hrem_le) hr'_sq_approx
      _ ≤ 10 * Real.pi * α ^ 5 := by
          have hpi : 0 < Real.pi := Real.pi_pos
          nlinarith [pow_nonneg (le_of_lt hα0) 5]
  refine ⟨?_, hperim_err⟩
  have h1 := (abs_le.mp hperim_err).2
  have hsqrt_sq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt (le_of_lt hα0)
  have hdom : (Real.pi / 2) * α ^ 4 + 10 * Real.pi * α ^ 5 < 2 * Real.pi * α ^ ((7 : ℝ) / 2) := by
    rw [poissonRadius_pow72 hα0]
    have hα_lt : (1 / 2 : ℝ) * α + 10 * α ^ 2 < 2 * Real.sqrt α := by
      have hα_eq : α = Real.sqrt α * Real.sqrt α := by linarith [hsqrt_sq]
      nlinarith [Real.sqrt_pos.mpr hα0]
    calc (Real.pi / 2) * α ^ 4 + 10 * Real.pi * α ^ 5
        = (Real.pi * α ^ 3) * ((1 / 2 : ℝ) * α + 10 * α ^ 2) := by ring
      _ < (Real.pi * α ^ 3) * (2 * Real.sqrt α) := mul_lt_mul_of_pos_left hα_lt (by positivity)
      _ = 2 * Real.pi * (α ^ 3 * Real.sqrt α) := by ring
  linarith

private lemma poissonRadius_dtn_sq_est {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2500) :
    |(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (dtnOp (poissonRadius α) θ) ^ 2) -
      (Real.pi / 2) * α ^ 4| ≤ (20 * Real.pi) * α ^ 5 := by
  have hα1 : α < 1 := by linarith
  set q : ℝ := 1 - α
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hf_c2 : ContDiff ℝ 2 (poissonRadius α) :=
    (poissonRadius_contDiff_omega hα0 hα1).of_le (by simp)
  rw [integral_dtnOp_sq hf_c2 (poissonRadius_periodic α)]
  have hterm : ∀ m : ℕ,
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) ^ 2 *
        ((fourierCos (poissonRadius α) (m + 1)) ^ 2 +
          (fourierSin (poissonRadius α) (m + 1)) ^ 2) =
      (4 * α ^ 7) * ((((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1) +
        (-2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1)) := by
    intro m
    rw [fourierCos_poissonRadius hα0 hα1 (m + 1) (by omega),
        fourierSin_poissonRadius hα0 hα1 (m + 1)]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpowq : (q ^ (m + 1)) ^ 2 = (q ^ 2) ^ (m + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hsq : (-2 * α ^ ((7 : ℝ) / 2) * q ^ (m + 1)) ^ 2 = 4 * α ^ 7 * (q ^ 2) ^ (m + 1) := by
      calc (-2 * α ^ ((7 : ℝ) / 2) * q ^ (m + 1)) ^ 2
          = 4 * (α ^ ((7 : ℝ) / 2)) ^ 2 * (q ^ (m + 1)) ^ 2 := by ring
        _ = 4 * α ^ 7 * (q ^ 2) ^ (m + 1) := by rw [poissonRadius_pow72_sq hα0, hpowq]
    change ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) ^ 2 *
        ((-2 * α ^ ((7 : ℝ) / 2) * q ^ (m + 1)) ^ 2 + 0 ^ 2) = _
    rw [hsq]
    field_simp [hm0]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hq2_lt1 : q ^ 2 < 1 := by nlinarith
  have hsum1 : HasSum (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1))
      (q ^ 2 * (1 + q ^ 2) / (1 - q ^ 2) ^ 3) :=
    hasSum_nat_sq_mul_pow (by rw [abs_of_nonneg (sq_nonneg q)]; exact hq2_lt1)
  have hsum_q2 : Summable (fun m : ℕ => (q ^ 2) ^ (m + 1)) :=
    summable_q_succ (sq_nonneg q) hq2_lt1
  have hsum2 : Summable (fun m : ℕ => (-2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1)) := by
    refine Summable.of_norm_bounded (g := fun m => 2 * (q ^ 2) ^ (m + 1)) (hsum_q2.mul_left 2) ?_
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg q) _)]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hinv : 0 < 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ∧ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 :=
      ⟨by positivity, (div_le_one (by linarith)).mpr hm1⟩
    have habs : |-2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    exact mul_le_mul_of_nonneg_right habs (pow_nonneg (sq_nonneg q) _)
  rw [hsum1.summable.tsum_add hsum2, hsum1.tsum_eq]
  obtain ⟨hr'_sq_int, hr'_sq_approx⟩ := poissonRadius_deriv_sq_int hα0 hα
  have hmain_eq :
      (1 / 2 : ℝ) * (Real.pi * (4 * α ^ 7 * (q ^ 2 * (1 + q ^ 2) / (1 - q ^ 2) ^ 3))) =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2 := by
    rw [hr'_sq_int]
    have h1q2 : 1 - q ^ 2 = α * (2 - α) := by dsimp only [q]; ring
    rw [h1q2]
    have hαne : α ≠ 0 := ne_of_gt hα0
    have h2αne : 2 - α ≠ 0 := by linarith
    field_simp [hαne, h2αne]
    dsimp only [q]; ring
  have htail_abs :
      |∑' m : ℕ, (-2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1)| ≤ 2 / α := by
    calc |∑' m : ℕ, (-2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1)|
        ≤ ∑' m : ℕ, |(-2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum2.norm
      _ ≤ ∑' m : ℕ, 2 * (q ^ 2) ^ (m + 1) := by
          refine hsum2.abs.tsum_le_tsum (fun m => ?_) (hsum_q2.mul_left 2)
          rw [abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg q) _)]
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            nlinarith
          have hinv : 0 < 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ∧ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 :=
            ⟨by positivity, (div_le_one (by linarith)).mpr hm1⟩
          have habs : |-2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
          exact mul_le_mul_of_nonneg_right habs (pow_nonneg (sq_nonneg q) _)
      _ = 2 * (q ^ 2 / (1 - q ^ 2)) := by
          rw [tsum_mul_left]
          have hq2_sum : ∑' m : ℕ, (q ^ 2) ^ (m + 1) = q ^ 2 / (1 - q ^ 2) := by
            have heq : (fun m : ℕ => (q ^ 2) ^ (m + 1)) = fun m => q ^ 2 * (q ^ 2) ^ m :=
              funext fun m => pow_succ' (q ^ 2) m
            rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2_lt1, div_eq_mul_inv]
          rw [hq2_sum]
      _ ≤ 2 / α := by
          have h1q2_ge : α ≤ 1 - q ^ 2 := by dsimp only [q]; nlinarith
          have h1q2_pos : 0 < 1 - q ^ 2 := by linarith
          rw [mul_div_assoc', div_le_div_iff₀ h1q2_pos hα0]
          nlinarith
  have hsplit :
      (1 / 2 : ℝ) * (Real.pi * (4 * α ^ 7 *
        (q ^ 2 * (1 + q ^ 2) / (1 - q ^ 2) ^ 3 +
          ∑' m : ℕ, (-2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1)))) -
        (Real.pi / 2) * α ^ 4 =
      ((1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2) -
        (Real.pi / 2) * α ^ 4) +
      (2 * Real.pi * α ^ 7) *
        (∑' m : ℕ, (-2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1)) := by
    rw [← hmain_eq]; ring
  rw [hsplit]
  calc |((1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2) -
            (Real.pi / 2) * α ^ 4) +
          (2 * Real.pi * α ^ 7) *
            (∑' m : ℕ, (-2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1))|
      ≤ |(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (poissonRadius α) θ) ^ 2) -
            (Real.pi / 2) * α ^ 4| +
          |(2 * Real.pi * α ^ 7) *
            (∑' m : ℕ, (-2 + 1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (q ^ 2) ^ (m + 1))| := abs_add_le _ _
    _ ≤ 2 * Real.pi * α ^ 5 + (2 * Real.pi * α ^ 7) * (2 / α) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * α ^ 7)]
        exact add_le_add hr'_sq_approx (mul_le_mul_of_nonneg_left htail_abs (by positivity))
    _ = 2 * Real.pi * α ^ 5 + 4 * Real.pi * α ^ 6 := by field_simp [ne_of_gt hα0]; ring
    _ ≤ (20 * Real.pi) * α ^ 5 := by
        have hα6 : α ^ 6 ≤ α ^ 5 := by rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt hα0) 5]
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith [pow_nonneg (le_of_lt hα0) 5]

/-! ### Main Theorem `C04` (`thm_1_1_poisson_core_proved`) -/

/-- `C04`: Theorem 1.1(2) real-analytic strictly convex Poisson-kernel family `Ω_α` geometry,
flux-energy cancellation, and exact boundary overhang. -/
theorem thm_1_1_poisson_core_proved :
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
  refine ⟨1 / 2500, by norm_num, 20 * Real.pi, by positivity, by norm_num, ?_⟩
  intro α hα0 hα
  have hα1 : α < 1 := by linarith
  have hr_pos_hi : ∀ θ, 0 < poissonRadius α θ ∧
      poissonRadius α θ ≤ 1 - (1 / 2 : ℝ) * α ^ ((9 : ℝ) / 2) := fun θ =>
    ⟨by linarith [(poissonRadius_bounds hα0 hα θ).1], (poissonRadius_bounds hα0 hα θ).2⟩
  have hdiam : ∀ p ∈ polarDomain (poissonRadius α), ∀ q' ∈ polarDomain (poissonRadius α),
      distSq2D p q' < (2 - α ^ ((9 : ℝ) / 2)) ^ 2 := by
    intro p hp q' hq'
    rcases hp with ⟨ρ₁, θ₁, hρ₁0, hρ₁lt, rfl⟩
    rcases hq' with ⟨ρ₂, θ₂, hρ₂0, hρ₂lt, rfl⟩
    have hρ₁R : ρ₁ < 1 - (1 / 2 : ℝ) * α ^ ((9 : ℝ) / 2) :=
      lt_of_lt_of_le hρ₁lt (poissonRadius_bounds hα0 hα θ₁).2
    have hρ₂R : ρ₂ < 1 - (1 / 2 : ℝ) * α ^ ((9 : ℝ) / 2) :=
      lt_of_lt_of_le hρ₂lt (poissonRadius_bounds hα0 hα θ₂).2
    have hsum_lt : ρ₁ + ρ₂ < 2 - α ^ ((9 : ℝ) / 2) := by linarith
    unfold distSq2D
    have hsc1 : (Real.sin θ₁) ^ 2 + (Real.cos θ₁) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₁
    have hsc2 : (Real.sin θ₂) ^ 2 + (Real.cos θ₂) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₂
    have hcs : -1 ≤ Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ := by
      rw [← Real.cos_sub]; exact Real.neg_one_le_cos _
    have hexpand :
        (ρ₁ * Real.cos θ₁ - ρ₂ * Real.cos θ₂) ^ 2 + (ρ₁ * Real.sin θ₁ - ρ₂ * Real.sin θ₂) ^ 2 =
        ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) := by
      nlinarith [hsc1, hsc2]
    rw [hexpand]
    have hle : ρ₁ ^ 2 + ρ₂ ^ 2 -
        2 * ρ₁ * ρ₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) ≤ (ρ₁ + ρ₂) ^ 2 := by
      nlinarith [mul_nonneg hρ₁0 hρ₂0]
    have hlt : (ρ₁ + ρ₂) ^ 2 < (2 - α ^ ((9 : ℝ) / 2)) ^ 2 := by nlinarith
    linarith
  obtain ⟨harea_lt, harea_err_tight⟩ := poissonRadius_area_est hα0 hα
  obtain ⟨hperim_lt, hperim_err_tight⟩ := poissonRadius_perim_est hα0 hα
  have hflux_err :
      |(polarPerim (poissonRadius α) - 2 * polarArea (poissonRadius α)) -
        (2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4)| ≤
      (20 * Real.pi) * α ^ 5 := by
    have heq : (polarPerim (poissonRadius α) - 2 * polarArea (poissonRadius α)) -
        (2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4) =
        (polarPerim (poissonRadius α) -
          (2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4)) -
        2 * (polarArea (poissonRadius α) - (Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2))) := by ring
    rw [heq]
    calc |(polarPerim (poissonRadius α) -
              (2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4)) -
            2 * (polarArea (poissonRadius α) - (Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2)))|
        ≤ |polarPerim (poissonRadius α) -
              (2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4)| +
            2 * |polarArea (poissonRadius α) - (Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2))| := by
          have := abs_sub (polarPerim (poissonRadius α) -
              (2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4))
              (2 * (polarArea (poissonRadius α) - (Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2))))
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          exact this
      _ ≤ 10 * Real.pi * α ^ 5 + 2 * (2 * Real.pi * α ^ 6) :=
          add_le_add hperim_err_tight (mul_le_mul_of_nonneg_left harea_err_tight (by norm_num))
      _ ≤ (20 * Real.pi) * α ^ 5 := by
          have hα6 : α ^ 6 ≤ α ^ 5 := by rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt hα0) 5]
          have hpi : 0 < Real.pi := Real.pi_pos
          nlinarith [pow_nonneg (le_of_lt hα0) 5]
  have hover : Real.sqrt 2 * α ^ ((7 : ℝ) / 4) - 2 * α ^ ((3 : ℝ) / 2) < 0 := by
    have hsplit : α ^ ((7 : ℝ) / 4) = α ^ ((3 : ℝ) / 2) * α ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hα0]; norm_num
    rw [hsplit]
    have hpos32 : 0 < α ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hα0 _
    have h14_lt : α ^ ((1 : ℝ) / 4) < 1 := Real.rpow_lt_one (le_of_lt hα0) hα1 (by norm_num)
    have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hmul : Real.sqrt 2 * α ^ ((1 : ℝ) / 4) < 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.rpow_pos_of_pos hα0 ((1 : ℝ) / 4)]
    nlinarith
  refine ⟨poissonRadius_contDiff_omega hα0 hα1, hr_pos_hi, hdiam,
    poissonRadius_strictly_convex hα0 hα, harea_lt, ?_, hperim_lt, ?_, hflux_err,
    poissonRadius_dtn_sq_est hα0 hα, dtnOp_poissonRadius_zero hα0 hα1, hover⟩
  · calc |polarArea (poissonRadius α) - (Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2))|
        ≤ 2 * Real.pi * α ^ 6 := harea_err_tight
      _ ≤ (20 * Real.pi) * α ^ 6 := by nlinarith [Real.pi_pos, pow_nonneg (le_of_lt hα0) 6]
  · calc |polarPerim (poissonRadius α) -
            (2 * Real.pi - 2 * Real.pi * α ^ ((7 : ℝ) / 2) + (Real.pi / 2) * α ^ 4)|
        ≤ 10 * Real.pi * α ^ 5 := hperim_err_tight
      _ ≤ (20 * Real.pi) * α ^ 5 := by nlinarith [Real.pi_pos, pow_nonneg (le_of_lt hα0) 5]

end LopezCMC.Proofs
