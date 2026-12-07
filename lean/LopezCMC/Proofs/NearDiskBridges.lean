module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.ExternalInputs
import LopezCMC.Proofs.PositiveKernel
import LopezCMC.Proofs.EllipseCore
import LopezCMC.Proofs.PoissonCore
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Track A, `C03`, `C05`, `C07`: Near-Disk Non-Existence & Sharp Dichotomy Bridges

Proves the three bridge-conditional near-disk PDE theorems of Theorems 1.1 and 1.2:
- `C03`: `thm_1_1_ellipses_nonexistence_proved` (non-existence on `E_ε` for small `ε > 0`),
- `C05`: `thm_1_1_poisson_nonexistence_proved` (simultaneous non-existence on `Ω_α` for small `α > 0`),
- `C07`: `thm_1_2_dichotomy_proved` (sharp near-disk solvability dichotomy at `δ_crit(f)`).
-/

namespace LopezCMC.Proofs

open LopezCMC
open scoped ContDiff

/-! ### `C03`: Non-Existence on Near-Circular Ellipses `E_ε` -/

/-- `C03`: Theorem 1.1(1) non-existence of classical CMC-1 solutions on near-circular ellipses `E_ε`
given `NearDiskEllipseBridgeProp`. -/
theorem thm_1_1_ellipses_nonexistence_proved (hBridge : NearDiskEllipseBridgeProp) :
    ∃ ε₀ > 0, ε₀ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      polarArea (ellipseRadius ε) < Real.pi ∧ ¬ HasClassicalCMC1 (ellipseDomain ε) := by
  obtain ⟨harea, ⟨ε₁, hε₁_pos, C₁, hC₁_pos, hε₁_lt1, hflux⟩, _, _⟩ := thm_1_1_ellipse_core_proved
  by_contra hno
  push Not at hno
  -- For every `k : ℕ`, extract `0 < ε_k < min ε₁ (1 / (k + 2))` admitting a classical CMC-1 solution.
  have hex : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < min ε₁ (1 / ((k : ℝ) + 2)) ∧
      HasClassicalCMC1 (ellipseDomain ε) := by
    intro k
    set δ : ℝ := min ε₁ (1 / ((k : ℝ) + 2))
    have hδ_pos : 0 < δ := lt_min hε₁_pos (by positivity)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) hε₁_lt1
    obtain ⟨ε, hε0, hεlt, hbad⟩ := hno δ hδ_pos hδ_lt1
    have hε1 : ε < 1 := lt_trans hεlt hδ_lt1
    exact ⟨ε, hε0, hεlt, hbad (harea ε hε0 hε1).2⟩
  choose ε_seq hε_pos hε_lt hε_sol using hex
  have hε_tend : ∀ δ > 0, ∃ K : ℕ, ∀ k ≥ K, ε_seq k < δ := by
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    refine ⟨K, fun k hk => ?_⟩
    have h1 : ε_seq k < 1 / ((k : ℝ) + 2) := lt_of_lt_of_le (hε_lt k) (min_le_right _ _)
    have hk_gt : 1 / δ < (k : ℝ) + 2 := by
      have hk_ge : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2 : 1 / ((k : ℝ) + 2) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      have h3 := (div_lt_iff₀ hδ).mp hk_gt
      linarith
    exact lt_trans h1 h2
  obtain ⟨c, N3, C_err, K₀, hCerr_nn, hc_tend, hN3_nn, hN3_exp, hflux_br⟩ :=
    hBridge ε_seq hε_pos hε_tend hε_sol
  -- Choose `η > 0` small enough to absorb `C_err` and `C₁` errors.
  set η : ℝ := min (1 / (100 * (C_err + C₁ + 1))) (1 / 100)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨K₁, hK₁⟩ := hε_tend η hη_pos
  obtain ⟨K₂, hK₂⟩ := hc_tend η hη_pos
  set k : ℕ := max K₀ (max K₁ K₂)
  have hk0 : K₀ ≤ k := le_max_left _ _
  have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk2 : K₂ ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  set ε : ℝ := ε_seq k
  have hε0 : 0 < ε := hε_pos k
  have hε_lt_ε₁ : ε < ε₁ := lt_of_lt_of_le (hε_lt k) (min_le_left _ _)
  have hε_lt_η : ε < η := hK₁ k hk1
  have hc_lt_η : |c k| < η := hK₂ k hk2
  have hη_le_inv : η ≤ 1 / (100 * (C_err + C₁ + 1)) := min_le_left _ _
  have hη_le_100 : η ≤ 1 / 100 := min_le_right _ _
  have hCerr_η : C_err * η ≤ 1 / 100 := by
    have h1 : C_err * η ≤ C_err * (1 / (100 * (C_err + C₁ + 1))) :=
      mul_le_mul_of_nonneg_left hη_le_inv hCerr_nn
    have h2 : C_err / (100 * (C_err + C₁ + 1)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [show C_err * (1 / (100 * (C_err + C₁ + 1))) = C_err / (100 * (C_err + C₁ + 1)) by ring]
  have hC1_η : C₁ * η ≤ 1 / 100 := by
    have h1 : C₁ * η ≤ C₁ * (1 / (100 * (C_err + C₁ + 1))) :=
      mul_le_mul_of_nonneg_left hη_le_inv (le_of_lt hC₁_pos)
    have h2 : C₁ / (100 * (C_err + C₁ + 1)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [show C₁ * (1 / (100 * (C_err + C₁ + 1))) = C₁ / (100 * (C_err + C₁ + 1)) by ring]
  -- Combine bridge flux balance with `thm_1_1_ellipse_core_proved` to bound `|c k| ≤ (4/3) ε`.
  have hfb := (abs_le.mp (hflux_br k hk0)).2
  have hfc := (abs_le.mp (hflux ε hε0 hε_lt_ε₁).2).2
  have hmixed : ε ^ 2 * |c k| ≤ ε ^ 3 + |c k| ^ 3 := by
    by_cases hle : |c k| ≤ ε
    · have : ε ^ 2 * |c k| ≤ ε ^ 3 := by nlinarith [sq_nonneg ε]
      linarith [pow_nonneg (abs_nonneg (c k)) 3]
    · push Not at hle
      have hsq : ε ^ 2 ≤ |c k| ^ 2 := pow_le_pow_left₀ (le_of_lt hε0) (le_of_lt hle) 2
      have : ε ^ 2 * |c k| ≤ |c k| ^ 3 := by
        calc ε ^ 2 * |c k| ≤ |c k| ^ 2 * |c k| := mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
          _ = |c k| ^ 3 := by ring
      linarith only [this, pow_nonneg (le_of_lt hε0) 3]
  have hCerr_c : C_err * |c k| ≤ 1 / 100 := by
    calc C_err * |c k| ≤ C_err * η := mul_le_mul_of_nonneg_left (le_of_lt hc_lt_η) hCerr_nn
      _ ≤ 1 / 100 := hCerr_η
  have hCerr_ε : C_err * ε ≤ 1 / 100 := by
    calc C_err * ε ≤ C_err * η := mul_le_mul_of_nonneg_left (le_of_lt hε_lt_η) hCerr_nn
      _ ≤ 1 / 100 := hCerr_η
  have hC1_ε2 : C₁ * ε ^ 2 ≤ 1 / 100 := by
    have hε_le1 : ε ≤ 1 := by linarith
    have h1 : C₁ * ε ≤ 1 / 100 := by
      calc C₁ * ε ≤ C₁ * η := mul_le_mul_of_nonneg_left (le_of_lt hε_lt_η) (le_of_lt hC₁_pos)
        _ ≤ 1 / 100 := hC1_η
    nlinarith [mul_nonneg (le_of_lt hC₁_pos) (le_of_lt hε0)]
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hck_sq : (c k) ^ 2 ≤ ((4 / 3 : ℝ) * ε) ^ 2 := by
    have h1 : Real.pi * (c k) ^ 2 ≤ (11 / 8 : ℝ) * Real.pi * ε ^ 2 +
        C₁ * ε ^ 4 + 2 * C_err * (|c k| ^ 3 + ε ^ 3) := by
      have h3 : C_err * (|c k| ^ 3 + ε ^ 2 * |c k| + ε ^ 3) ≤ 2 * C_err * (|c k| ^ 3 + ε ^ 3) := by
        have := mul_le_mul_of_nonneg_left hmixed hCerr_nn
        linarith only [this]
      linarith only [hfb, hfc, h3]
    have hc3_le : 2 * C_err * |c k| ^ 3 ≤ (1 / 50 : ℝ) * (c k) ^ 2 := by
      have heq : 2 * C_err * |c k| ^ 3 = (2 * (C_err * |c k|)) * (c k) ^ 2 := by
        rw [pow_succ', sq_abs]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hCerr_c]) (sq_nonneg (c k))
    have hε3_le : 2 * C_err * ε ^ 3 ≤ (1 / 50 : ℝ) * ε ^ 2 := by
      have heq : 2 * C_err * ε ^ 3 = (2 * (C_err * ε)) * ε ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hCerr_ε]) (sq_nonneg ε)
    have hC1_le : C₁ * ε ^ 4 ≤ (1 / 100 : ℝ) * ε ^ 2 := by
      have heq : C₁ * ε ^ 4 = (C₁ * ε ^ 2) * ε ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hC1_ε2 (sq_nonneg ε)
    have hmain : (Real.pi - 1 / 50) * (c k) ^ 2 ≤ ((11 / 8 : ℝ) * Real.pi + 3 / 100) * ε ^ 2 := by
      linarith only [h1, hc3_le, hε3_le, hC1_le]
    have hratio : (11 / 8 : ℝ) * Real.pi + 3 / 100 ≤ (16 / 9 : ℝ) * (Real.pi - 1 / 50) := by
      linarith only [hpi_gt3]
    have hstep : (Real.pi - 1 / 50) * (c k) ^ 2 ≤ (Real.pi - 1 / 50) * ((16 / 9 : ℝ) * ε ^ 2) := by
      have := mul_le_mul_of_nonneg_right hratio (sq_nonneg ε)
      linarith only [hmain, this]
    have hle : (c k) ^ 2 ≤ (16 / 9 : ℝ) * ε ^ 2 :=
      le_of_mul_le_mul_left hstep (by linarith only [hpi_gt3])
    linarith only [hle, show ((4 / 3 : ℝ) * ε) ^ 2 = (16 / 9 : ℝ) * ε ^ 2 by ring]
  have hck_abs : |c k| ≤ (4 / 3 : ℝ) * ε := by
    have h1 := Real.sqrt_le_sqrt hck_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : 0 ≤ (4 / 3 : ℝ) * ε)] at h1
    exact h1
  -- Evaluate `N3 k (π / 2)` where `cos (2 * (π / 2)) = -1`, contradicting `0 ≤ N3 k (π / 2)`.
  have hN3_hi := (abs_le.mp (hN3_exp k hk0 (Real.pi / 2))).2
  have hcos_pi : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  rw [hcos_pi] at hN3_hi
  have hN3_pos := hN3_nn k hk0 (Real.pi / 2)
  have hck_hi : c k ≤ (4 / 3 : ℝ) * ε := (abs_le.mp hck_abs).2
  have herr_small : C_err * (ε ^ 2 + (c k) ^ 2) ≤ (1 / 10 : ℝ) * ε := by
    have hsum : ε ^ 2 + (c k) ^ 2 ≤ 3 * ε ^ 2 := by
      linarith only [hck_sq, sq_nonneg ε, show ((4 / 3 : ℝ) * ε) ^ 2 = (16 / 9 : ℝ) * ε ^ 2 by ring]
    calc C_err * (ε ^ 2 + (c k) ^ 2) ≤ C_err * (3 * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hCerr_nn
      _ = 3 * (C_err * ε) * ε := by ring
      _ ≤ (1 / 10 : ℝ) * ε := mul_le_mul_of_nonneg_right (by linarith only [hCerr_ε]) (le_of_lt hε0)
  linarith only [hN3_hi, hN3_pos, hck_hi, herr_small, hε0]

/-! ### `C05`: Simultaneous Non-Existence on Real-Analytic Strictly Convex Domains `Ω_α` -/

/-- `C05`: Theorem 1.1(2) simultaneous non-existence of classical CMC-1 solutions on the
real-analytic strictly convex Poisson-kernel family `Ω_α` given `NearDiskPoissonBridgeProp`. -/
theorem thm_1_1_poisson_nonexistence_proved (hBridge : NearDiskPoissonBridgeProp) :
    ∃ α₀ > 0, α₀ < (1 / 10 : ℝ) ∧ ∀ α : ℝ, 0 < α → α < α₀ →
      ContDiff ℝ ω (poissonRadius α) ∧
      (∀ θ : ℝ, 0 < polarCurvature (poissonRadius α) θ) ∧
      polarArea (poissonRadius α) < Real.pi ∧
      polarPerim (poissonRadius α) < 2 * Real.pi ∧
      (∀ p ∈ polarDomain (poissonRadius α), ∀ q ∈ polarDomain (poissonRadius α),
        distSq2D p q < (2 - α ^ ((9 : ℝ) / 2)) ^ 2) ∧
      ¬ HasClassicalCMC1 (polarDomain (poissonRadius α)) := by
  obtain ⟨α₁, hα₁_pos, C₁, hC₁_pos, hα₁_lt, hcore⟩ := thm_1_1_poisson_core_proved
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ α : ℝ, 0 < α ∧ α < min α₁ (1 / ((k : ℝ) + 2)) ∧
      HasClassicalCMC1 (polarDomain (poissonRadius α)) := by
    intro k
    set δ : ℝ := min α₁ (1 / ((k : ℝ) + 2))
    have hδ_pos : 0 < δ := lt_min hα₁_pos (by positivity)
    have hδ_lt : δ < (1 / 10 : ℝ) := lt_of_le_of_lt (min_le_left _ _) hα₁_lt
    obtain ⟨α, hα0, hαlt, hbad⟩ := hno δ hδ_pos hδ_lt
    have hα_lt1 : α < α₁ := lt_of_lt_of_le hαlt (min_le_left _ _)
    have hc := hcore α hα0 hα_lt1
    exact ⟨α, hα0, hαlt, hbad hc.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.1⟩
  choose α_seq hα_pos hα_lt hα_sol using hex
  have hα_tend : ∀ δ > 0, ∃ K : ℕ, ∀ k ≥ K, α_seq k < δ := by
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    refine ⟨K, fun k hk => ?_⟩
    have h1 : α_seq k < 1 / ((k : ℝ) + 2) := lt_of_lt_of_le (hα_lt k) (min_le_right _ _)
    have hk_gt : 1 / δ < (k : ℝ) + 2 := by
      have hk_ge : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2 : 1 / ((k : ℝ) + 2) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      have h3 := (div_lt_iff₀ hδ).mp hk_gt
      linarith
    exact lt_trans h1 h2
  obtain ⟨c, N3, C_err, K₀, hCerr_nn, hc_tend, hN3_nn, hN3_exp, hflux_br⟩ :=
    hBridge α_seq hα_pos hα_tend hα_sol
  -- Choose `η > 0` small enough so `α^{1/4} < 1/10`, `C_err η ≤ 1/100`, `C₁ η ≤ 1/100`.
  set η : ℝ := min (1 / (100 * (C_err + C₁ + 1))) (1 / 10000)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨K₁, hK₁⟩ := hα_tend η hη_pos
  obtain ⟨K₂, hK₂⟩ := hc_tend η hη_pos
  set k : ℕ := max K₀ (max K₁ K₂)
  have hk0 : K₀ ≤ k := le_max_left _ _
  have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk2 : K₂ ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  set α : ℝ := α_seq k
  have hα0 : 0 < α := hα_pos k
  have hα_lt_α₁ : α < α₁ := lt_of_lt_of_le (hα_lt k) (min_le_left _ _)
  have hα_lt_η : α < η := hK₁ k hk1
  have hc_lt_η : |c k| < η := hK₂ k hk2
  have hη_le_inv : η ≤ 1 / (100 * (C_err + C₁ + 1)) := min_le_left _ _
  have hη_le_small : η ≤ 1 / 10000 := min_le_right _ _
  have hα_small : α < 1 / 10000 := lt_of_lt_of_le hα_lt_η hη_le_small
  have hCerr_η : C_err * η ≤ 1 / 100 := by
    have h1 : C_err * η ≤ C_err * (1 / (100 * (C_err + C₁ + 1))) :=
      mul_le_mul_of_nonneg_left hη_le_inv hCerr_nn
    have h2 : C_err / (100 * (C_err + C₁ + 1)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [show C_err * (1 / (100 * (C_err + C₁ + 1))) = C_err / (100 * (C_err + C₁ + 1)) by ring]
  have hC1_η : C₁ * η ≤ 1 / 100 := by
    have h1 : C₁ * η ≤ C₁ * (1 / (100 * (C_err + C₁ + 1))) :=
      mul_le_mul_of_nonneg_left hη_le_inv (le_of_lt hC₁_pos)
    have h2 : C₁ / (100 * (C_err + C₁ + 1)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [show C₁ * (1 / (100 * (C_err + C₁ + 1))) = C₁ / (100 * (C_err + C₁ + 1)) by ring]
  have hCerr_c : C_err * |c k| ≤ 1 / 100 :=
    le_trans (mul_le_mul_of_nonneg_left (le_of_lt hc_lt_η) hCerr_nn) hCerr_η
  have hCerr_α : C_err * α ≤ 1 / 100 :=
    le_trans (mul_le_mul_of_nonneg_left (le_of_lt hα_lt_η) hCerr_nn) hCerr_η
  have hC1_α : C₁ * α ≤ 1 / 100 :=
    le_trans (mul_le_mul_of_nonneg_left (le_of_lt hα_lt_η) (le_of_lt hC₁_pos)) hC1_η
  -- Pull core estimates for `α`:
  have hcore_α := hcore α hα0 hα_lt_α₁
  have hflux_hi := (abs_le.mp hcore_α.2.2.2.2.2.2.2.2.1).2
  have hdtn_lo := (abs_le.mp hcore_α.2.2.2.2.2.2.2.2.2.1).1
  have hdtn_zero := hcore_α.2.2.2.2.2.2.2.2.2.2.1
  have hbr_hi := (abs_le.mp (hflux_br k hk0)).2
  -- Flux balance cancels `(π/2) α⁴`, giving `π (c k)² ≤ 2π α^{7/2} + ...`, hence `|c k| ≤ 2 α^{7/4}`!
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hα5_le : α ^ 5 ≤ α * α ^ ((7 : ℝ) / 2) := by
    have hpow : α ^ 5 = α ^ ((3 : ℝ) / 2) * α ^ ((7 : ℝ) / 2) := by
      rw [← Real.rpow_add hα0, ← Real.rpow_natCast α 5]; norm_num
    rw [hpow]
    have h32_le : α ^ ((3 : ℝ) / 2) ≤ α := by
      calc α ^ ((3 : ℝ) / 2) ≤ α ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hα0 (by linarith) (by norm_num)
        _ = α := Real.rpow_one α
    exact mul_le_mul_of_nonneg_right h32_le (le_of_lt (Real.rpow_pos_of_pos hα0 _))
  have hck_sq : (c k) ^ 2 ≤ (2 * α ^ ((7 : ℝ) / 4)) ^ 2 := by
    have hmixed : |c k| * α ^ 3 ≤ (c k) ^ 2 * α + α ^ 5 := by
      have hsq : 0 ≤ α * (|c k| - α ^ 2) ^ 2 := mul_nonneg (le_of_lt hα0) (sq_nonneg _)
      have heq : α * (|c k| - α ^ 2) ^ 2 = (c k) ^ 2 * α - 2 * |c k| * α ^ 3 + α ^ 5 := by
        rw [sub_sq, sq_abs]; ring
      have hnn : 0 ≤ |c k| * α ^ 3 := mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hα0) 3)
      linarith only [hsq, heq, hnn]
    have h1 : Real.pi * (c k) ^ 2 ≤ 2 * Real.pi * α ^ ((7 : ℝ) / 2) +
        2 * C₁ * α ^ 5 + C_err * (|c k| ^ 3 + 2 * (c k) ^ 2 * α + 2 * α ^ 5) := by
      have h2 : C_err * (|c k| ^ 3 + (c k) ^ 2 * α + |c k| * α ^ 3 + α ^ 5) ≤
          C_err * (|c k| ^ 3 + 2 * (c k) ^ 2 * α + 2 * α ^ 5) :=
        mul_le_mul_of_nonneg_left (by linarith only [hmixed]) hCerr_nn
      linarith only [hflux_hi, hdtn_lo, hbr_hi, h2]
    have hc3_le : C_err * |c k| ^ 3 ≤ (1 / 100 : ℝ) * (c k) ^ 2 := by
      have heq : C_err * |c k| ^ 3 = (C_err * |c k|) * (c k) ^ 2 := by rw [pow_succ', sq_abs]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hCerr_c (sq_nonneg (c k))
    have hc2α_le : C_err * (2 * (c k) ^ 2 * α) ≤ (1 / 50 : ℝ) * (c k) ^ 2 := by
      have heq : C_err * (2 * (c k) ^ 2 * α) = 2 * (C_err * α) * (c k) ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hCerr_α]) (sq_nonneg (c k))
    have hα72_pos : 0 < α ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos hα0 _
    have hα5_err : 2 * C₁ * α ^ 5 + C_err * (2 * α ^ 5) ≤ (1 / 25 : ℝ) * α ^ ((7 : ℝ) / 2) := by
      have h2C1 : 2 * C₁ * α ^ 5 ≤ 2 * (C₁ * α) * α ^ ((7 : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_left hα5_le (show (0 : ℝ) ≤ 2 * C₁ by positivity)
        linarith only [this]
      have h2Ce : C_err * (2 * α ^ 5) ≤ 2 * (C_err * α) * α ^ ((7 : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_left hα5_le (show (0 : ℝ) ≤ 2 * C_err by positivity)
        linarith only [this]
      have hcomb : (2 * (C₁ * α) + 2 * (C_err * α)) * α ^ ((7 : ℝ) / 2) ≤ (1 / 25 : ℝ) * α ^ ((7 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hC1_α, hCerr_α]) (le_of_lt hα72_pos)
      linarith only [h2C1, h2Ce, hcomb]
    have hmain : (Real.pi - 3 / 100) * (c k) ^ 2 ≤ (2 * Real.pi + 1 / 25) * α ^ ((7 : ℝ) / 2) := by
      linarith only [h1, hc3_le, hc2α_le, hα5_err]
    have hratio : 2 * Real.pi + 1 / 25 ≤ 4 * (Real.pi - 3 / 100) := by linarith only [hpi_gt3]
    have hstep : (Real.pi - 3 / 100) * (c k) ^ 2 ≤ (Real.pi - 3 / 100) * (4 * α ^ ((7 : ℝ) / 2)) := by
      have := mul_le_mul_of_nonneg_right hratio (le_of_lt hα72_pos)
      linarith only [hmain, this]
    have hle : (c k) ^ 2 ≤ 4 * α ^ ((7 : ℝ) / 2) :=
      le_of_mul_le_mul_left hstep (by linarith only [hpi_gt3])
    have hpow74 : (2 * α ^ ((7 : ℝ) / 4)) ^ 2 = 4 * α ^ ((7 : ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast (α ^ ((7 : ℝ) / 4)) 2, ← Real.rpow_mul (le_of_lt hα0)]
      norm_num
    linarith only [hle, hpow74]
  have hck_abs : |c k| ≤ 2 * α ^ ((7 : ℝ) / 4) := by
    have h1 := Real.sqrt_le_sqrt hck_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : 0 ≤ 2 * α ^ ((7 : ℝ) / 4))] at h1
    exact h1
  -- Show `dtnOp (poissonRadius α) 0 ≤ -(3/2) α^{3/2}`:
  have hα32_pos : 0 < α ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hα0 _
  have hα14_lt : α ^ ((1 : ℝ) / 4) < 1 / 10 := by
    have h4 : (α ^ ((1 : ℝ) / 4)) ^ 4 = α := by
      rw [← Real.rpow_natCast (α ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (le_of_lt hα0)]
      norm_num
    by_contra hge
    push Not at hge
    have : (1 / 10 : ℝ) ^ 4 ≤ (α ^ ((1 : ℝ) / 4)) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
    rw [h4] at this
    linarith
  have hdtn_hi : dtnOp (poissonRadius α) 0 ≤ -(3 / 2 : ℝ) * α ^ ((3 : ℝ) / 2) := by
    rw [hdtn_zero]
    have hlog : Real.log (1 / α) ≤ 1 / α := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hα0)
      linarith
    have hbracket : (3 / 4 : ℝ) / α ^ 2 ≤ (1 - α) / α ^ 2 - Real.log (1 / α) := by
      have h1 : Real.log (1 / α) ≤ α / α ^ 2 := by
        have heq : α / α ^ 2 = 1 / α := by field_simp [ne_of_gt hα0]
        linarith
      have h2 : (1 - 2 * α) / α ^ 2 ≤ (1 - α) / α ^ 2 - Real.log (1 / α) := by
        have : (1 - 2 * α) / α ^ 2 = (1 - α) / α ^ 2 - α / α ^ 2 := by ring
        linarith
      have h3 : (3 / 4 : ℝ) / α ^ 2 ≤ (1 - 2 * α) / α ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg α)
      linarith
    have hmul : -2 * α ^ ((7 : ℝ) / 2) * ((1 - α) / α ^ 2 - Real.log (1 / α)) ≤
        -2 * α ^ ((7 : ℝ) / 2) * ((3 / 4 : ℝ) / α ^ 2) := by
      have hneg : -2 * α ^ ((7 : ℝ) / 2) ≤ 0 := by
        have := Real.rpow_pos_of_pos hα0 ((7 : ℝ) / 2); linarith
      exact mul_le_mul_of_nonpos_left hbracket hneg
    have hpow_simp : -2 * α ^ ((7 : ℝ) / 2) * ((3 / 4 : ℝ) / α ^ 2) = -(3 / 2 : ℝ) * α ^ ((3 : ℝ) / 2) := by
      have hsplit : α ^ ((7 : ℝ) / 2) = α ^ ((3 : ℝ) / 2) * α ^ 2 := by
        rw [← Real.rpow_natCast α 2, ← Real.rpow_add hα0]; norm_num
      rw [hsplit]
      field_simp [ne_of_gt hα0]
      ring
    linarith
  -- Evaluate `N3 k 0` to contradict `0 ≤ N3 k 0`:
  have hN3_hi := (abs_le.mp (hN3_exp k hk0 0)).2
  have hN3_pos := hN3_nn k hk0 0
  have hck_hi : c k ≤ (1 / 5 : ℝ) * α ^ ((3 : ℝ) / 2) := by
    have hsplit : α ^ ((7 : ℝ) / 4) = α ^ ((1 : ℝ) / 4) * α ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hα0]; norm_num
    have h1 := (abs_le.mp hck_abs).2
    rw [hsplit] at h1
    have h2 : 2 * (α ^ ((1 : ℝ) / 4) * α ^ ((3 : ℝ) / 2)) ≤ (1 / 5 : ℝ) * α ^ ((3 : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_right (by linarith only [hα14_lt] : 2 * α ^ ((1 : ℝ) / 4) ≤ 1 / 5)
        (le_of_lt hα32_pos)
      linarith only [this]
    linarith only [h1, h2]
  have herr_hi : C_err * ((c k) ^ 2 + |c k| * α + α ^ 3) ≤ (1 / 5 : ℝ) * α ^ ((3 : ℝ) / 2) := by
    have h1 : (c k) ^ 2 ≤ 4 * α * α ^ ((3 : ℝ) / 2) := by
      have hpow : (2 * α ^ ((7 : ℝ) / 4)) ^ 2 = 4 * α ^ ((7 : ℝ) / 2) := by
        rw [mul_pow, ← Real.rpow_natCast (α ^ ((7 : ℝ) / 4)) 2, ← Real.rpow_mul (le_of_lt hα0)]
        norm_num
      have hsplit : α ^ ((7 : ℝ) / 2) = α ^ 2 * α ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast α 2, ← Real.rpow_add hα0]; norm_num
      have hα2_le : α ^ 2 ≤ α := by nlinarith only [hα0, hα_small]
      rw [hpow, hsplit] at hck_sq
      have h4 := mul_le_mul_of_nonneg_right hα2_le (le_of_lt hα32_pos)
      linarith only [hck_sq, h4]
    have h2 : |c k| * α ≤ 2 * α * α ^ ((3 : ℝ) / 2) := by
      have hsplit : α ^ ((7 : ℝ) / 4) ≤ α ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hα0 (by linarith only [hα_small]) (by norm_num)
      have ha := mul_le_mul_of_nonneg_right hck_abs (le_of_lt hα0)
      have hb := mul_le_mul_of_nonneg_left hsplit (show (0 : ℝ) ≤ 2 * α by positivity)
      linarith only [ha, hb]
    have h3 : α ^ 3 ≤ α * α ^ ((3 : ℝ) / 2) := by
      have hsplit : α ^ 3 = α ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_add hα0, ← Real.rpow_natCast α 3]; norm_num
      have h32_le : α ^ ((3 : ℝ) / 2) ≤ α := by
        calc α ^ ((3 : ℝ) / 2) ≤ α ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hα0 (by linarith only [hα_small]) (by norm_num)
          _ = α := Real.rpow_one α
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right h32_le (le_of_lt hα32_pos)
    have hsum : (c k) ^ 2 + |c k| * α + α ^ 3 ≤ 7 * α * α ^ ((3 : ℝ) / 2) := by
      linarith only [h1, h2, h3]
    calc C_err * ((c k) ^ 2 + |c k| * α + α ^ 3)
        ≤ C_err * (7 * α * α ^ ((3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hsum hCerr_nn
      _ = 7 * (C_err * α) * α ^ ((3 : ℝ) / 2) := by ring
      _ ≤ (1 / 5 : ℝ) * α ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hCerr_α]) (le_of_lt hα32_pos)
  linarith only [hN3_hi, hN3_pos, hck_hi, hdtn_hi, herr_hi, hα32_pos]

/-! ### `C07`: Sharp Near-Disk Solvability Dichotomy (Theorem 1.2(2)) -/

/-- `C07`: Theorem 1.2(2) sharp near-disk solvability dichotomy given `NearDiskDichotomyBridgeProp`. -/
theorem thm_1_2_dichotomy_proved (R : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (δ : ℝ)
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
  obtain ⟨hmu_pos, hmu_le, _, hdelta_pos⟩ :=
    thm_1_2_positive_kernel_proved f hf_c2 hf_per hf_mean hf_mode
  refine ⟨hdelta_pos, ?_, ?_⟩
  · -- Non-existence direction: `δ < deltaCrit f = (muMinus f)² - lambdaArea f`.
    intro hδ_lt
    -- Find a global minimizer `θ₀ ∈ [0, 2π]` with `dtnOp f θ₀ = -muMinus f`.
    have hcont : Continuous (dtnOp f) := dtnOp_continuous hf_c2 hf_per
    have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
    obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
    have hθ₀_eq : dtnOp f θ₀ = -muMinus f := by
      unfold muMinus
      have hbdd : BddBelow (Set.image (dtnOp f) (Set.Icc 0 (2 * Real.pi))) :=
        (isCompact_Icc.image hcont).bddBelow
      have hle1 : sInf (Set.image (dtnOp f) (Set.Icc 0 (2 * Real.pi))) ≤ dtnOp f θ₀ :=
        csInf_le hbdd ⟨θ₀, hθ₀_mem, rfl⟩
      have hle2 : dtnOp f θ₀ ≤ sInf (Set.image (dtnOp f) (Set.Icc 0 (2 * Real.pi))) := by
        refine le_csInf (hne.image (dtnOp f)) ?_
        rintro _ ⟨θ, hθ, rfl⟩
        exact hθ₀_min hθ
      linarith
    by_contra hno
    push Not at hno
    have hex : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((k : ℝ) + 2) ∧
        HasClassicalCMC1 (polarDomain (R ε)) := by
      intro k
      exact hno (1 / ((k : ℝ) + 2)) (by positivity)
    choose ε_seq hε_pos hε_lt hε_sol using hex
    have hε_tend : ∀ η > 0, ∃ K : ℕ, ∀ k ≥ K, ε_seq k < η := by
      intro η hη
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
      refine ⟨K, fun k hk => ?_⟩
      have hk_gt : 1 / η < (k : ℝ) + 2 := by
        have hk_ge : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have h2 : 1 / ((k : ℝ) + 2) < η := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have h3 := (div_lt_iff₀ hη).mp hk_gt
        linarith
      exact lt_trans (hε_lt k) h2
    obtain ⟨c, N3, hN3_nn, hbr⟩ := hBridge.1 ε_seq hε_pos hε_tend hε_sol
    set M : ℝ := muMinus f
    set s : ℝ := δ + lambdaArea f
    have hs_lt : s < M ^ 2 := by
      dsimp only [M, s]
      unfold deltaCrit at hδ_lt
      linarith
    have hmax_lt : max 0 s < M ^ 2 := max_lt (sq_pos_of_pos hmu_pos) hs_lt
    set t : ℝ := Real.sqrt (max 0 s + (M ^ 2 - max 0 s) / 2)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith [le_max_left (0 : ℝ) s])
    have ht_sq : t ^ 2 = max 0 s + (M ^ 2 - max 0 s) / 2 :=
      Real.sq_sqrt (by linarith [le_max_left (0 : ℝ) s])
    have hs_lt_tsq : s < t ^ 2 := by linarith [le_max_right (0 : ℝ) s]
    have ht_lt_M : t < M := by
      have ht_sq_lt : t ^ 2 < M ^ 2 := by linarith
      nlinarith
    -- Pick `η > 0` small enough for both `|c k| ≤ t ε_k` and `N3 k θ₀ < 0`.
    set η : ℝ := min (1 / 2) (min ((t ^ 2 - s) / (2 * (t ^ 2 + 1))) ((M - t) / (2 * (1 + t))))
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη_flux : η * (t ^ 2 + 1) ≤ (t ^ 2 - s) / 2 := by
      have h1 : η ≤ (t ^ 2 - s) / (2 * (t ^ 2 + 1)) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ t ^ 2 + 1)
      have heq : (t ^ 2 - s) / (2 * (t ^ 2 + 1)) * (t ^ 2 + 1) = (t ^ 2 - s) / 2 := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < t ^ 2 + 1)]
      linarith
    have hη_over : η * (1 + t) < M - t := by
      have h1 : η ≤ (M - t) / (2 * (1 + t)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + t)
      have heq : (M - t) / (2 * (1 + t)) * (1 + t) = (M - t) / 2 := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < 1 + t)]
      linarith
    obtain ⟨K, hK⟩ := hbr η hη_pos
    obtain ⟨hN3_est, hflux_est⟩ := hK K le_rfl
    set ε : ℝ := ε_seq K
    have hε0 : 0 < ε := hε_pos K
    have hfb := (abs_le.mp hflux_est).2
    have hck_sq : (c K) ^ 2 ≤ (t * ε) ^ 2 := by
      have h1 : (1 - η) * (c K) ^ 2 ≤ (s + η) * ε ^ 2 := by linarith
      have h2 : s + η ≤ (1 - η) * t ^ 2 := by linarith
      have h3 : (1 - η) * (c K) ^ 2 ≤ (1 - η) * (t ^ 2 * ε ^ 2) := by
        calc (1 - η) * (c K) ^ 2 ≤ (s + η) * ε ^ 2 := h1
          _ ≤ ((1 - η) * t ^ 2) * ε ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ε)
          _ = (1 - η) * (t ^ 2 * ε ^ 2) := by ring
      have h4 : (c K) ^ 2 ≤ t ^ 2 * ε ^ 2 := by nlinarith
      linarith [show (t * ε) ^ 2 = t ^ 2 * ε ^ 2 by ring]
    have hck_abs : |c K| ≤ t * ε := by
      have h1 := Real.sqrt_le_sqrt hck_sq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : 0 ≤ t * ε)] at h1
      exact h1
    have hN3_hi := (abs_le.mp (hN3_est θ₀)).2
    rw [hθ₀_eq] at hN3_hi
    have hN3_pos := hN3_nn K θ₀
    have hck_hi : c K ≤ t * ε := (abs_le.mp hck_abs).2
    have hη_bound : η * (ε + |c K|) ≤ η * (1 + t) * ε := by
      have : ε + |c K| ≤ (1 + t) * ε := by linarith
      nlinarith
    nlinarith
  · -- Existence direction: `δ > deltaCrit f = (muMinus f)² - lambdaArea f`.
    intro hδ_gt
    unfold deltaCrit at hδ_gt
    have hs_gt : (muMinus f) ^ 2 < δ + lambdaArea f := by linarith
    have hs_pos : 0 < δ + lambdaArea f := lt_trans (sq_pos_of_pos hmu_pos) hs_gt
    set c_star : ℝ := Real.sqrt (δ + lambdaArea f)
    have hc_pos : 0 < c_star := Real.sqrt_pos.mpr hs_pos
    have hc_sq : c_star ^ 2 = δ + lambdaArea f := Real.sq_sqrt (le_of_lt hs_pos)
    have hmu_lt_c : muMinus f < c_star := by
      nlinarith
    refine hBridge.2 ⟨c_star, hc_pos, hc_sq, fun θ => ?_⟩
    have hle := hmu_le θ
    linarith

end LopezCMC.Proofs
