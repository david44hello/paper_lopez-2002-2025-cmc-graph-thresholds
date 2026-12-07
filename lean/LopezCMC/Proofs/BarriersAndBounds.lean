module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.Thresholds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Track B: Half-Cylinder Barrier PDE, Barbosa--do Carmo Branch, Width Necessity, & Isoperimetric Chain

Proves `lem_5_1_half_cylinder_pde` (C19), `sec_6_barbosa_lower_branch` (C21),
`sec_7_width_necessity` (C22), and the algebraic parts of `sec_1_isoperimetric_chain` (C20).
-/

namespace LopezCMC.Proofs

open LopezCMC

private lemma hasDerivAt_halfCylCap {x₀ x : ℝ} (hpos : 0 < (1 / 4 : ℝ) - (x - x₀) ^ 2) :
    HasDerivAt (halfCylCap x₀) ((x₀ - x) / Real.sqrt ((1 / 4 : ℝ) - (x - x₀) ^ 2)) x := by
  unfold halfCylCap
  have h1 : HasDerivAt (fun t : ℝ => t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
  have h2 : HasDerivAt (fun t : ℝ => (t - x₀) ^ 2) (2 * (x - x₀) ^ (2 - 1) * 1) x := h1.pow 2
  have h3 : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) - (t - x₀) ^ 2)
      (0 - (2 * (x - x₀) ^ (2 - 1) * 1)) x := (hasDerivAt_const x (1 / 4 : ℝ)).sub h2
  have h4 : HasDerivAt (fun t : ℝ => Real.sqrt ((1 / 4 : ℝ) - (t - x₀) ^ 2))
      ((0 - (2 * (x - x₀) ^ (2 - 1) * 1)) / (2 * Real.sqrt ((1 / 4 : ℝ) - (x - x₀) ^ 2))) x :=
    h3.sqrt hpos.ne'
  have h5 : HasDerivAt (halfCylCap x₀)
      ((0 - (2 * (x - x₀) ^ (2 - 1) * 1)) / (2 * Real.sqrt ((1 / 4 : ℝ) - (x - x₀) ^ 2))) x :=
    h4.sub_const (Real.sqrt ((1 / 4 : ℝ) - x₀ ^ 2))
  refine h5.congr_deriv ?_
  have hsq : Real.sqrt ((1 / 4 : ℝ) - (x - x₀) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  set s := Real.sqrt ((1 / 4 : ℝ) - (x - x₀) ^ 2)
  field_simp [hsq]
  ring

/-- Lemma 5.1(1) (`C19`): Explicit horizontal half-cylinder barrier PDE and boundary slope. -/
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
  constructor
  · intro x₀ hx₀_pos hx₀_lt
    have h0_pos : 0 < (1 / 4 : ℝ) - (0 - x₀) ^ 2 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [halfCylCap]
    · unfold halfCylCap
      have hhalf : Real.sqrt ((1 / 4 : ℝ) - (x₀ - x₀) ^ 2) = (1 / 2 : ℝ) := by
        have : (1 / 4 : ℝ) - (x₀ - x₀) ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by norm_num)]
      rw [hhalf]
    · have hd := hasDerivAt_halfCylCap (x₀ := x₀) (x := 0) h0_pos
      simpa using hd
    · intro x hx
      have h_eq : (fun t => deriv (halfCylCap x₀) t /
            Real.sqrt (1 + (deriv (halfCylCap x₀) t) ^ 2)) =ᶠ[nhds x]
          (fun t => 2 * (x₀ - t)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        have ht_pos : 0 < (1 / 4 : ℝ) - (t - x₀) ^ 2 := by
          have : (t - x₀) ^ 2 < x₀ ^ 2 := by nlinarith [ht.1, ht.2]
          nlinarith
        have hdt : deriv (halfCylCap x₀) t =
            (x₀ - t) / Real.sqrt ((1 / 4 : ℝ) - (t - x₀) ^ 2) :=
          (hasDerivAt_halfCylCap ht_pos).deriv
        rw [hdt]
        set d := (1 / 4 : ℝ) - (t - x₀) ^ 2
        have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr ht_pos
        set s := Real.sqrt d
        have hsq : s ^ 2 = d := Real.sq_sqrt ht_pos.le
        have h1 : 1 + ((x₀ - t) / s) ^ 2 = ((1 / 2 : ℝ) / s) ^ 2 := by
          rw [div_pow, div_pow, hsq]
          have hd_eq : d + (x₀ - t) ^ 2 = (1 / 2 : ℝ) ^ 2 := by dsimp [d]; ring
          have hd_ne : d ≠ 0 := ht_pos.ne'
          field_simp [hd_ne]
          linarith [hd_eq]
        rw [h1, Real.sqrt_sq (by positivity)]
        field_simp [hs_pos.ne']
      rw [h_eq.deriv_eq]
      have hlin : HasDerivAt (fun t : ℝ => 2 * (x₀ - t)) (-2) x := by
        have hsub : HasDerivAt (fun t : ℝ => x₀ - t) (0 - 1) x :=
          (hasDerivAt_const x x₀).sub (hasDerivAt_id x)
        refine (hsub.const_mul (2 : ℝ)).congr_deriv ?_
        ring
      exact hlin.deriv
  · intro Mstar hM_pos hM_lt
    dsimp only
    set x₀ := Real.sqrt (Mstar * (1 - Mstar))
    have hprod_pos : 0 < Mstar * (1 - Mstar) := by nlinarith
    have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr hprod_pos
    have hx₀_sq : x₀ ^ 2 = Mstar * (1 - Mstar) := Real.sq_sqrt hprod_pos.le
    have hdiff : (1 / 4 : ℝ) - x₀ ^ 2 = ((1 / 2 : ℝ) - Mstar) ^ 2 := by
      rw [hx₀_sq]; ring
    have hsqrt_diff : Real.sqrt ((1 / 4 : ℝ) - x₀ ^ 2) = (1 / 2 : ℝ) - Mstar := by
      rw [hdiff, Real.sqrt_sq (by linarith)]
    have hx₀_lt : x₀ < (1 / 2 : ℝ) := by
      have hsq_lt : x₀ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [hx₀_sq]; nlinarith
      nlinarith [hx₀_pos]
    refine ⟨hx₀_pos, hx₀_lt, ?_, ?_⟩
    · unfold halfCylCap
      have hhalf : Real.sqrt ((1 / 4 : ℝ) - (x₀ - x₀) ^ 2) = (1 / 2 : ℝ) := by
        have : (1 / 4 : ℝ) - (x₀ - x₀) ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by norm_num)]
      rw [hhalf, hsqrt_diff]
      ring
    · rw [hsqrt_diff]

/-- Section 6, Case 1 (`C21`): Barbosa--do Carmo lower-branch area bound. -/
theorem sec_6_barbosa_lower_branch (ε₀ A : ℝ)
    (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < Real.sqrt 3 * Real.pi)
    (_hA_nonneg : 0 ≤ A) (hA_le : A ≤ 2 * Real.pi)
    (hBdC : 4 * Real.pi * A - A ^ 2 ≤ (Real.sqrt 3 * Real.pi - ε₀) ^ 2) :
    A ≤ 2 * Real.pi - Real.sqrt (4 * Real.pi ^ 2 - (Real.sqrt 3 * Real.pi - ε₀) ^ 2) ∧
    2 * Real.pi - Real.sqrt (4 * Real.pi ^ 2 - (Real.sqrt 3 * Real.pi - ε₀) ^ 2) < Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set L := Real.sqrt 3 * Real.pi - ε₀
  have hL_pos : 0 < L := by linarith
  have hL_lt : L < Real.sqrt 3 * Real.pi := by linarith
  have hL_sq : L ^ 2 < 3 * Real.pi ^ 2 := by
    have hsq : (Real.sqrt 3 * Real.pi) ^ 2 = 3 * Real.pi ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  have hrad_gt : Real.pi ^ 2 < 4 * Real.pi ^ 2 - L ^ 2 := by linarith
  have hsqrt_gt : Real.pi < Real.sqrt (4 * Real.pi ^ 2 - L ^ 2) := by
    simpa [Real.sqrt_sq hpi.le] using Real.sqrt_lt_sqrt (sq_nonneg Real.pi) hrad_gt
  constructor
  · have hsq_le : 4 * Real.pi ^ 2 - L ^ 2 ≤ (2 * Real.pi - A) ^ 2 := by nlinarith
    have hsqrt_le : Real.sqrt (4 * Real.pi ^ 2 - L ^ 2) ≤ 2 * Real.pi - A := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * Real.pi - A)]
      exact Real.sqrt_le_sqrt hsq_le
    linarith
  · linarith

/-- Section 7 (`C22`): Necessity of minimal width `w ≤ 1` via long rectangles violating Heinz. -/
theorem sec_7_width_necessity (w L₁ : ℝ) (hw : 1 < w) (hL₁ : max w (w / (w - 1)) < L₁) :
    2 * (L₁ * w) > 2 * (L₁ + w) := by
  have hw1 : 0 < w - 1 := by linarith
  have h1 : w / (w - 1) < L₁ := lt_of_le_of_lt (le_max_right _ _) hL₁
  have h2 : w < L₁ * (w - 1) := (div_lt_iff₀ hw1).mp h1
  linarith

/-- Algebraic part of Section 1 (`C20`): strict threshold chain `(3) ⇒ (2) ⇒ (1)` and
Bieberbach diameter corollary. -/
theorem sec_1_isoperimetric_chain_alg :
    (∀ (A L D H : ℝ), 0 ≤ A → 0 ≤ L → 0 ≤ D → H ≠ 0 →
      L ≤ Real.pi * D → 4 * Real.pi * A ≤ L ^ 2 →
      (D * |H| < 2 → L * |H| < 2 * Real.pi) ∧
      (L * |H| < 2 * Real.pi → A * H ^ 2 < Real.pi) ∧
      (D * |H| < Real.sqrt 3 → L * |H| < Real.sqrt 3 * Real.pi)) ∧
    (∀ (A D H : ℝ), 0 ≤ A → 0 ≤ D → H ≠ 0 → 4 * A ≤ Real.pi * D ^ 2 →
      D * |H| < 2 * Rmax → A * H ^ 2 < Rmax ^ 2 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro A L D H hA hL hD hH hLD hAL
    have hHabs : 0 < |H| := abs_pos.mpr hH
    refine ⟨?_, ?_, ?_⟩
    · intro hDH
      have h1 : L * |H| ≤ Real.pi * D * |H| := by nlinarith
      have h2 : Real.pi * (D * |H|) < Real.pi * 2 := mul_lt_mul_of_pos_left hDH hpi
      linarith
    · intro hLH
      have h1 : 4 * Real.pi * (A * H ^ 2) ≤ (L * |H|) ^ 2 := by
        have hsq : H ^ 2 = |H| ^ 2 := (sq_abs H).symm
        rw [hsq]
        nlinarith [sq_nonneg |H|]
      have h2 : (L * |H|) ^ 2 < (2 * Real.pi) ^ 2 := by
        nlinarith [mul_nonneg hL hHabs.le]
      have h3 : 4 * Real.pi * (A * H ^ 2) < 4 * Real.pi * Real.pi := by linarith
      nlinarith
    · intro hDH
      have h1 : L * |H| ≤ Real.pi * D * |H| := by nlinarith
      have h2 : Real.pi * (D * |H|) < Real.pi * Real.sqrt 3 := mul_lt_mul_of_pos_left hDH hpi
      linarith
  · intro A D H hA hD hH hAD hDH
    have hHabs : 0 < |H| := abs_pos.mpr hH
    have h1 : 4 * (A * H ^ 2) ≤ Real.pi * (D * |H|) ^ 2 := by
      have hsq : H ^ 2 = |H| ^ 2 := (sq_abs H).symm
      rw [hsq]
      nlinarith [sq_nonneg |H|]
    have h2 : (D * |H|) ^ 2 < (2 * Rmax) ^ 2 := by
      nlinarith [mul_nonneg hD hHabs.le]
    have h3 : Real.pi * (D * |H|) ^ 2 < Real.pi * (2 * Rmax) ^ 2 :=
      mul_lt_mul_of_pos_left h2 hpi
    linarith

end LopezCMC.Proofs
