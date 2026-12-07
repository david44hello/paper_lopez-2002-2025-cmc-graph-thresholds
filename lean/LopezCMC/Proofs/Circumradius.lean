module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.Thresholds
public import LopezCMC.Defs.ExternalInputs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Track B: Slice-Adapted Circumradius Threshold `R_crit` (Theorem 1.4)

Proves `thm_1_4_circumradius_core` (C15) and `thm_1_4_circumradius_existence` (C16),
together with 12-digit certified bounds for `Real.pi` (via Machin's formula) and
alternating Taylor bounds for `Real.cos` reused in `ElemCircumradius.lean`.
-/

namespace LopezCMC.Proofs

open LopezCMC

/-! ### Part 1: 12-Digit `Real.pi` via Machin's Formula & Alternating `arctan` Series -/

private noncomputable def atanSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => atanSum n x + (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (2 * n + 1 : ℝ)

private noncomputable def geomAltSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => geomAltSum n x + (-1 : ℝ) ^ n * x ^ (2 * n)

private lemma atanSum_zero (n : ℕ) : atanSum n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [atanSum, ih, zero_pow (Nat.succ_ne_zero (2 * k))]

private lemma geomAltSum_mul (n : ℕ) (x : ℝ) :
    (1 + x ^ 2) * geomAltSum n x = 1 - (-1 : ℝ) ^ n * x ^ (2 * n) := by
  induction n with
  | zero => simp [geomAltSum]
  | succ k ih =>
    simp only [geomAltSum, mul_add]
    rw [ih]
    rw [show 2 * k + 2 * 1 = 2 * k + 2 by ring, pow_add, pow_succ]
    ring

private lemma hasDerivAt_atanSum (n : ℕ) (x : ℝ) :
    HasDerivAt (atanSum n) (geomAltSum n x) x := by
  induction n with
  | zero =>
    have : atanSum 0 = fun _ => (0 : ℝ) := rfl
    rw [this]
    exact hasDerivAt_const x (0 : ℝ)
  | succ k ih =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * k + 1) x
    have hterm : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        ((-1 : ℝ) ^ k * x ^ (2 * k)) x := by
      have h1 := (hpow.const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1 : ℝ))
      refine h1.congr_deriv ?_
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
    exact ih.add hterm

private lemma atan_taylor_even (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    atanSum (2 * m) x ≤ Real.arctan x := by
  set f : ℝ → ℝ := fun t => Real.arctan t - atanSum (2 * m) t
  have hf0 : f 0 = 0 := by simp [f, atanSum_zero]
  have hderiv : ∀ t : ℝ, HasDerivAt f
      (((-1 : ℝ) ^ (2 * m) * t ^ (2 * (2 * m))) / (1 + t ^ 2)) t := by
    intro t
    have h1 := (Real.hasDerivAt_arctan t).sub (hasDerivAt_atanSum (2 * m) t)
    refine h1.congr_deriv ?_
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hgm := geomAltSum_mul (2 * m) t
    field_simp [hden.ne']
    linarith [hgm]
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      have hneg1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rw [hneg1, one_mul]
      have hden : 0 < 1 + t ^ 2 := by positivity
      have hnum : 0 ≤ t ^ (2 * (2 * m)) := by
        rw [show 2 * (2 * m) = 2 * (2 * m) from rfl, pow_mul]
        positivity
      exact div_nonneg hnum hden.le
  have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  linarith [hf0]

private lemma atan_taylor_odd (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ atanSum (2 * m + 1) x := by
  set f : ℝ → ℝ := fun t => Real.arctan t - atanSum (2 * m + 1) t
  have hf0 : f 0 = 0 := by simp [f, atanSum_zero]
  have hderiv : ∀ t : ℝ, HasDerivAt f
      (((-1 : ℝ) ^ (2 * m + 1) * t ^ (2 * (2 * m + 1))) / (1 + t ^ 2)) t := by
    intro t
    have h1 := (Real.hasDerivAt_arctan t).sub (hasDerivAt_atanSum (2 * m + 1) t)
    refine h1.congr_deriv ?_
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hgm := geomAltSum_mul (2 * m + 1) t
    field_simp [hden.ne']
    linarith [hgm]
  have hanti : AntitoneOn f (Set.Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      have hneg1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hneg1]
      have hden : 0 < 1 + t ^ 2 := by positivity
      have hnum : 0 ≤ t ^ (2 * (2 * m + 1)) := by
        rw [pow_mul]; positivity
      have : -1 * t ^ (2 * (2 * m + 1)) ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg this hden.le
  have := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  linarith [hf0]

private lemma tan_add_of_cos_ne_zero {x y : ℝ} (hx : Real.cos x ≠ 0) (hy : Real.cos y ≠ 0)
    (hden : 1 - Real.tan x * Real.tan y ≠ 0) :
    Real.tan (x + y) = (Real.tan x + Real.tan y) / (1 - Real.tan x * Real.tan y) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at hden
  rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  have hcos_xy : Real.cos x * Real.cos y - Real.sin x * Real.sin y ≠ 0 := by
    intro h0
    apply hden
    field_simp [hx, hy]
    linarith
  field_simp [hx, hy, hcos_xy]

private lemma tan_sub_of_cos_ne_zero {x y : ℝ} (hx : Real.cos x ≠ 0) (hy : Real.cos y ≠ 0)
    (hden : 1 + Real.tan x * Real.tan y ≠ 0) :
    Real.tan (x - y) = (Real.tan x - Real.tan y) / (1 + Real.tan x * Real.tan y) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at hden
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  have hcos_xy : Real.cos x * Real.cos y + Real.sin x * Real.sin y ≠ 0 := by
    intro h0
    apply hden
    field_simp [hx, hy]
    linarith
  field_simp [hx, hy, hcos_xy]

private lemma machin_pi_div_four :
    4 * Real.arctan ((1 : ℝ) / 5) - Real.arctan ((1 : ℝ) / 239) = Real.pi / 4 := by
  set α := Real.arctan ((1 : ℝ) / 5)
  set γ := Real.arctan ((1 : ℝ) / 239)
  have hα_pos : 0 < α := Real.arctan_pos.mpr (by norm_num)
  have hγ_pos : 0 < γ := Real.arctan_pos.mpr (by norm_num)
  have hα_le : α ≤ (1 : ℝ) / 5 := by
    dsimp [α]
    simpa [atanSum] using atan_taylor_odd 0 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hγ_le : γ ≤ (1 : ℝ) / 239 := by
    dsimp [γ]
    simpa [atanSum] using atan_taylor_odd 0 (by norm_num : (0 : ℝ) ≤ 1 / 239)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos_ne : ∀ θ : ℝ, -(Real.pi / 2) < θ → θ < Real.pi / 2 → Real.cos θ ≠ 0 :=
    fun θ h1 h2 => (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne'
  have htan_α : Real.tan α = (1 : ℝ) / 5 := Real.tan_arctan _
  have htan_γ : Real.tan γ = (1 : ℝ) / 239 := Real.tan_arctan _
  have hcos_α : Real.cos α ≠ 0 := hcos_ne α (by linarith) (by linarith)
  have hcos_2α : Real.cos (2 * α) ≠ 0 := hcos_ne (2 * α) (by linarith) (by linarith)
  have hcos_4α : Real.cos (4 * α) ≠ 0 := hcos_ne (4 * α) (by linarith) (by linarith)
  have hcos_γ : Real.cos γ ≠ 0 := hcos_ne γ (by linarith) (by linarith)
  have htan_2α : Real.tan (2 * α) = (5 : ℝ) / 12 := by
    rw [two_mul, tan_add_of_cos_ne_zero hcos_α hcos_α (by rw [htan_α]; norm_num), htan_α]
    norm_num
  have htan_4α : Real.tan (4 * α) = (120 : ℝ) / 119 := by
    rw [show 4 * α = 2 * α + 2 * α by ring,
      tan_add_of_cos_ne_zero hcos_2α hcos_2α (by rw [htan_2α]; norm_num), htan_2α]
    norm_num
  have htan_diff : Real.tan (4 * α - γ) = Real.tan (Real.pi / 4) := by
    rw [tan_sub_of_cos_ne_zero hcos_4α hcos_γ (by rw [htan_4α, htan_γ]; norm_num),
      htan_4α, htan_γ, Real.tan_pi_div_four]
    norm_num
  have h1_mem : 4 * α - γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h2_mem : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  exact Real.strictMonoOn_tan.injOn h1_mem h2_mem htan_diff

lemma pi_tight_bounds :
    (785398163397 : ℝ) / 250000000000 < Real.pi ∧
    Real.pi < (3141592653591 : ℝ) / 1000000000000 := by
  have hα_lo := atan_taylor_even 4 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hα_hi := atan_taylor_odd 4 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hγ_lo := atan_taylor_even 1 (by norm_num : (0 : ℝ) ≤ 1 / 239)
  have hγ_hi := atan_taylor_odd 1 (by norm_num : (0 : ℝ) ≤ 1 / 239)
  have hnum_lo : (785398163397 : ℝ) / 250000000000 <
      4 * (4 * atanSum 8 ((1 : ℝ) / 5) - atanSum 3 ((1 : ℝ) / 239)) := by
    norm_num [atanSum]
  have hnum_hi : 4 * (4 * atanSum 9 ((1 : ℝ) / 5) - atanSum 2 ((1 : ℝ) / 239)) <
      (3141592653591 : ℝ) / 1000000000000 := by
    norm_num [atanSum]
  have hpi : Real.pi = 4 * (4 * Real.arctan ((1 : ℝ) / 5) - Real.arctan ((1 : ℝ) / 239)) := by
    linarith [machin_pi_div_four]
  constructor <;> linarith

lemma sqrt3_tight_bounds :
    (108253175473 : ℝ) / 62500000000 < Real.sqrt 3 ∧
    Real.sqrt 3 < (1732050807569 : ℝ) / 1000000000000 := by
  constructor
  · have hsq : ((108253175473 : ℝ) / 62500000000) ^ 2 < 3 := by norm_num
    have := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by norm_num)] at this
  · have hsq : (3 : ℝ) < ((1732050807569 : ℝ) / 1000000000000) ^ 2 := by norm_num
    have := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num)] at this

/-! ### Part 2: Alternating Taylor Bounds for `Real.cos x` -/

noncomputable def cosSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => cosSum n x + (-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ)

noncomputable def sinSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => sinSum n x + (-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)

private lemma cosSum_zero_succ (n : ℕ) : cosSum (n + 1) 0 = 1 := by
  induction n with
  | zero => simp [cosSum]
  | succ k ih =>
    change cosSum (k + 1) 0 + (-1 : ℝ) ^ (k + 1) * 0 ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) = 1
    rw [ih]
    simp [zero_pow (by omega : 2 * (k + 1) ≠ 0)]

private lemma sinSum_zero (n : ℕ) : sinSum n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sinSum, ih, zero_pow (Nat.succ_ne_zero (2 * k))]

private lemma hasDerivAt_sinSum (n : ℕ) (x : ℝ) :
    HasDerivAt (sinSum n) (cosSum n x) x := by
  induction n with
  | zero =>
    have : sinSum 0 = fun _ => (0 : ℝ) := rfl
    rw [this]; exact hasDerivAt_const x (0 : ℝ)
  | succ k ih =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * k + 1) x
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
        ((-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) x := by
      have h1 := (hpow.const_mul ((-1 : ℝ) ^ k)).div_const (((2 * k + 1).factorial : ℝ))
      refine h1.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hne2 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne1, hne2]
    exact ih.add hterm

private lemma hasDerivAt_cosSum (n : ℕ) (x : ℝ) :
    HasDerivAt (cosSum (n + 1)) (-sinSum n x) x := by
  induction n with
  | zero =>
    have : cosSum 1 = fun _ => (1 : ℝ) := by ext t; simp [cosSum]
    rw [this]; simpa [sinSum] using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * (k + 1)))
        (((2 * (k + 1) : ℕ) : ℝ) * x ^ (2 * k + 1)) x := by
      have := hasDerivAt_pow (2 * (k + 1)) x
      simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using this
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
        (-((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) x := by
      have h1 := (hpow.const_mul ((-1 : ℝ) ^ (k + 1))).div_const (((2 * (k + 1)).factorial : ℝ))
      refine h1.congr_deriv ?_
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hne1 : (((2 * k + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hne2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne1, hne2]
    have hsum := ih.add hterm
    refine hsum.congr_deriv ?_
    simp [sinSum]
    ring

lemma cos_taylor_alt (m : ℕ) :
    (∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosSum (2 * m + 1) x ∧ Real.sin x ≤ sinSum (2 * m + 1) x) ∧
    (∀ x : ℝ, 0 ≤ x → cosSum (2 * m + 2) x ≤ Real.cos x ∧ sinSum (2 * m + 2) x ≤ Real.sin x) := by
  have step_sin_le : ∀ n, (∀ t ≥ 0, Real.cos t ≤ cosSum n t) → ∀ x ≥ 0, Real.sin x ≤ sinSum n x := by
    intro n hC x hx
    set g : ℝ → ℝ := fun t => Real.sin t - sinSum n t
    have hg0 : g 0 = 0 := by simp [g, sinSum_zero]
    have hd : ∀ t, HasDerivAt g (Real.cos t - cosSum n t) t := fun t =>
      (Real.hasDerivAt_sin t).sub (hasDerivAt_sinSum n t)
    have hanti : AntitoneOn g (Set.Icc 0 x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      · exact fun t _ => (hd t).continuousAt.continuousWithinAt
      · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht; rw [(hd t).deriv]; linarith [hC t ht.1.le]
    have := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    linarith [hg0]
  have step_sin_ge : ∀ n, (∀ t ≥ 0, cosSum n t ≤ Real.cos t) → ∀ x ≥ 0, sinSum n x ≤ Real.sin x := by
    intro n hC x hx
    set g : ℝ → ℝ := fun t => Real.sin t - sinSum n t
    have hg0 : g 0 = 0 := by simp [g, sinSum_zero]
    have hd : ∀ t, HasDerivAt g (Real.cos t - cosSum n t) t := fun t =>
      (Real.hasDerivAt_sin t).sub (hasDerivAt_sinSum n t)
    have hmono : MonotoneOn g (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact fun t _ => (hd t).continuousAt.continuousWithinAt
      · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht; rw [(hd t).deriv]; linarith [hC t ht.1.le]
    have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    linarith [hg0]
  have step_cos_ge : ∀ n, (∀ t ≥ 0, Real.sin t ≤ sinSum n t) → ∀ x ≥ 0, cosSum (n + 1) x ≤ Real.cos x := by
    intro n hS x hx
    set f : ℝ → ℝ := fun t => Real.cos t - cosSum (n + 1) t
    have hf0 : f 0 = 0 := by simp [f, cosSum_zero_succ]
    have hd : ∀ t, HasDerivAt f (-(Real.sin t - sinSum n t)) t := fun t => by
      refine ((Real.hasDerivAt_cos t).sub (hasDerivAt_cosSum n t)).congr_deriv ?_; ring
    have hmono : MonotoneOn f (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact fun t _ => (hd t).continuousAt.continuousWithinAt
      · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht; rw [(hd t).deriv]; linarith [hS t ht.1.le]
    have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    linarith [hf0]
  have step_cos_le : ∀ n, (∀ t ≥ 0, sinSum n t ≤ Real.sin t) → ∀ x ≥ 0, Real.cos x ≤ cosSum (n + 1) x := by
    intro n hS x hx
    set f : ℝ → ℝ := fun t => Real.cos t - cosSum (n + 1) t
    have hf0 : f 0 = 0 := by simp [f, cosSum_zero_succ]
    have hd : ∀ t, HasDerivAt f (-(Real.sin t - sinSum n t)) t := fun t => by
      refine ((Real.hasDerivAt_cos t).sub (hasDerivAt_cosSum n t)).congr_deriv ?_; ring
    have hanti : AntitoneOn f (Set.Icc 0 x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      · exact fun t _ => (hd t).continuousAt.continuousWithinAt
      · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht; rw [(hd t).deriv]; linarith [hS t ht.1.le]
    have := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    linarith [hf0]
  induction m with
  | zero =>
    have hC1 : ∀ x ≥ 0, Real.cos x ≤ cosSum 1 x := fun x _ => by
      simpa [cosSum] using Real.cos_le_one x
    have hS1 := step_sin_le 1 hC1
    have hC2 := step_cos_ge 1 hS1
    have hS2 := step_sin_ge 2 hC2
    exact ⟨fun x hx => ⟨hC1 x hx, hS1 x hx⟩, fun x hx => ⟨hC2 x hx, hS2 x hx⟩⟩
  | succ k ih =>
    have hC_odd : ∀ x ≥ 0, Real.cos x ≤ cosSum (2 * (k + 1) + 1) x :=
      step_cos_le (2 * k + 2) (fun t ht => (ih.2 t ht).2)
    have hS_odd := step_sin_le (2 * (k + 1) + 1) hC_odd
    have hC_even : ∀ x ≥ 0, cosSum (2 * (k + 1) + 2) x ≤ Real.cos x :=
      step_cos_ge (2 * (k + 1) + 1) hS_odd
    have hS_even := step_sin_ge (2 * (k + 1) + 2) hC_even
    exact ⟨fun x hx => ⟨hC_odd x hx, hS_odd x hx⟩, fun x hx => ⟨hC_even x hx, hS_even x hx⟩⟩

/-! ### Part 3: Geometry and Monotonicity of `etaCirc`, `cCirc`, `betaCirc`, `Lseg` -/

lemma etaCirc_rad_eq (s : ℝ) (hs : s ^ 2 ≤ 1) :
    1 - ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2 = s ^ 2 - 1 / 4 - Real.sqrt (1 - s ^ 2) := by
  have hsq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
  nlinarith

lemma etaCirc_bounds {s : ℝ} (hs : s ∈ Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100)) :
    0 ≤ etaCirc s ∧ etaCirc s < (3 : ℝ) / 10 ∧ cCirc s < (4 : ℝ) / 5 ∧ cCirc s < s := by
  have hs_lo : Real.sqrt 3 / 2 ≤ s := hs.1
  have hs_hi : s ≤ (89 : ℝ) / 100 := hs.2
  have hs3_gt : (4 : ℝ) / 5 < Real.sqrt 3 / 2 := by
    have hsq : ((8 : ℝ) / 5) ^ 2 < 3 := by norm_num
    have := Real.sqrt_lt_sqrt (by positivity) hsq
    rw [Real.sqrt_sq (by norm_num)] at this
    linarith
  have hs_pos : 0 < s := by linarith
  have hs_sq_lo : (3 : ℝ) / 4 ≤ s ^ 2 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 = (3 : ℝ) / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hs_sq_hi : s ^ 2 ≤ ((89 : ℝ) / 100) ^ 2 := by nlinarith
  have h1s_lo : (2079 : ℝ) / 10000 ≤ 1 - s ^ 2 := by norm_num at hs_sq_hi; linarith
  have hsq1_gt : (4559 : ℝ) / 10000 < Real.sqrt (1 - s ^ 2) := by
    have h1 : ((4559 : ℝ) / 10000) ^ 2 < (2079 : ℝ) / 10000 := by norm_num
    have := Real.sqrt_lt_sqrt (by positivity) (lt_of_lt_of_le h1 h1s_lo)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hrad_lt : 1 - ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2 < ((3 : ℝ) / 10) ^ 2 := by
    rw [etaCirc_rad_eq s (by linarith)]
    norm_num at hs_sq_hi
    linarith
  have heta_lt : etaCirc s < (3 : ℝ) / 10 := by
    unfold etaCirc
    exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < (3 : ℝ) / 10)).mpr hrad_lt
  refine ⟨Real.sqrt_nonneg _, heta_lt, ?_, ?_⟩
  · unfold cCirc; linarith
  · unfold cCirc; linarith

lemma etaCirc_pos {s : ℝ} (hs1 : Real.sqrt 3 / 2 < s) (hs2 : s ≤ (89 : ℝ) / 100) :
    0 < etaCirc s := by
  have hs_pos : 0 < s := lt_trans (by positivity) hs1
  have hs_sq_gt : (3 : ℝ) / 4 < s ^ 2 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 = (3 : ℝ) / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnn : 0 ≤ Real.sqrt 3 / 2 := by positivity
    nlinarith
  have h1s_lt : 1 - s ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
  have hsq1_lt : Real.sqrt (1 - s ^ 2) < (1 / 2 : ℝ) := by
    have := Real.sqrt_lt_sqrt (by nlinarith) h1s_lt
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hrad_pos : 0 < 1 - ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
    nlinarith
  exact Real.sqrt_pos.mpr hrad_pos

lemma hasDerivAt_etaCirc {s : ℝ} (hs1 : Real.sqrt 3 / 2 < s) (hs2 : s ≤ (89 : ℝ) / 100) :
    HasDerivAt etaCirc (s * (2 + 1 / Real.sqrt (1 - s ^ 2)) / (2 * etaCirc s)) s := by
  have hs_pos : 0 < s := lt_trans (by positivity) hs1
  have h1s : 0 < 1 - s ^ 2 := by nlinarith
  have hsq1_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s
  have heta_pos : 0 < etaCirc s := etaCirc_pos hs1 hs2
  have hrad_pos : 0 < 1 - ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2 := by
    unfold etaCirc at heta_pos
    exact Real.sqrt_pos.mp heta_pos
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * s ^ (2 - 1)) s :=
    (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((0 - 2 * s ^ (2 - 1)) / (2 * Real.sqrt (1 - s ^ 2))) s :=
    h1.sqrt h1s.ne'
  have h3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) + Real.sqrt (1 - t ^ 2))
      ((0 - 2 * s ^ (2 - 1)) / (2 * Real.sqrt (1 - s ^ 2))) s :=
    ((hasDerivAt_const s (1 / 2 : ℝ)).add h2).congr_deriv (by ring)
  have h4 : HasDerivAt (fun t : ℝ => ((1 / 2 : ℝ) + Real.sqrt (1 - t ^ 2)) ^ 2)
      (2 * ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ (2 - 1) *
        ((0 - 2 * s ^ (2 - 1)) / (2 * Real.sqrt (1 - s ^ 2)))) s := by
    have := (hasDerivAt_pow 2 ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2))).comp s h3
    exact this
  have h5 : HasDerivAt (fun t : ℝ => 1 - ((1 / 2 : ℝ) + Real.sqrt (1 - t ^ 2)) ^ 2)
      (0 - 2 * ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ (2 - 1) *
        ((0 - 2 * s ^ (2 - 1)) / (2 * Real.sqrt (1 - s ^ 2)))) s :=
    (hasDerivAt_const s (1 : ℝ)).sub h4
  have h6 : HasDerivAt etaCirc
      ((0 - 2 * ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ (2 - 1) *
        ((0 - 2 * s ^ (2 - 1)) / (2 * Real.sqrt (1 - s ^ 2)))) / (2 * etaCirc s)) s :=
    h5.sqrt hrad_pos.ne'
  refine h6.congr_deriv ?_
  set r := Real.sqrt (1 - s ^ 2)
  set e := etaCirc s
  field_simp [hsq1_pos.ne', heta_pos.ne']
  norm_num
  ring

lemma hasDerivAt_cCirc_div {s : ℝ} (hs1 : Real.sqrt 3 / 2 < s) (hs2 : s ≤ (89 : ℝ) / 100) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => cCirc t / t) d s := by
  have hs_pos : 0 < s := lt_trans (by positivity) hs1
  have hbd := etaCirc_bounds ⟨hs1.le, hs2⟩
  have heta_pos : 0 < etaCirc s := etaCirc_pos hs1 hs2
  have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith
  have h1s_lt : 1 - s ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 = (3 : ℝ) / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnn : 0 ≤ Real.sqrt 3 / 2 := by positivity
    nlinarith
  have hsq1_lt : Real.sqrt (1 - s ^ 2) < (1 / 2 : ℝ) := by
    have := Real.sqrt_lt_sqrt h1s_pos.le h1s_lt
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hsq1_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s_pos
  have hηd := hasDerivAt_etaCirc hs1 hs2
  have hcd : HasDerivAt cCirc (s * (2 + 1 / Real.sqrt (1 - s ^ 2)) / (2 * etaCirc s)) s :=
    ((hasDerivAt_const s (1 / 2 : ℝ)).add hηd).congr_deriv (by ring)
  have hdiv := hcd.div (hasDerivAt_id' s) hs_pos.ne'
  refine ⟨_, ?_, hdiv⟩
  set e := etaCirc s
  set r := Real.sqrt (1 - s ^ 2)
  have hinv_gt : (2 : ℝ) < 1 / r := by
    rw [lt_div_iff₀ hsq1_pos]; linarith
  have hη'_gt : 2 * s / e < s * (2 + 1 / r) / (2 * e) := by
    rw [div_lt_div_iff₀ heta_pos (by positivity)]
    have h4 : (4 : ℝ) < 2 + 1 / r := by linarith
    have hmul : s * 4 * e < s * (2 + 1 / r) * e :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h4 hs_pos) heta_pos
    linarith
  have hs_sq_ge : (3 : ℝ) / 4 < s ^ 2 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 = (3 : ℝ) / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnn : 0 ≤ Real.sqrt 3 / 2 := by positivity
    nlinarith
  have hnum_pos : 0 < s * (s * (2 + 1 / r) / (2 * e)) - cCirc s * 1 := by
    have h1 : 2 * s ^ 2 / e < s * (s * (2 + 1 / r) / (2 * e)) := by
      have := mul_lt_mul_of_pos_left hη'_gt hs_pos
      ring_nf at this ⊢
      exact this
    have h2 : cCirc s < 2 * s ^ 2 / e := by
      rw [lt_div_iff₀ heta_pos]
      nlinarith only [hs_sq_ge, hbd.2.1, hbd.2.2.1, heta_pos]
    linarith
  have hnum_comm : s * (2 + 1 / r) / (2 * e) * s - cCirc s * 1 > 0 := by linarith
  exact div_pos hnum_comm (pow_pos hs_pos 2)

lemma betaCirc_mem_Ioo {s : ℝ} (hs : s ∈ Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100)) :
    betaCirc s ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hbd := etaCirc_bounds hs
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have hc_pos : 0 < cCirc s := by unfold cCirc; linarith [hbd.1]
  have hrat_pos : 0 < cCirc s / s := div_pos hc_pos hs_pos
  have hrat_lt : cCirc s / s < 1 := (div_lt_one hs_pos).mpr hbd.2.2.2
  unfold betaCirc
  constructor
  · exact Real.arccos_pos.mpr hrat_lt
  · exact Real.arccos_lt_pi_div_two.mpr hrat_pos

lemma hasDerivAt_betaCirc {s : ℝ} (hs1 : Real.sqrt 3 / 2 < s) (hs2 : s ≤ (89 : ℝ) / 100) :
    ∃ b' : ℝ, b' < 0 ∧ HasDerivAt betaCirc b' s := by
  obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_cCirc_div hs1 hs2
  have hbd := etaCirc_bounds ⟨hs1.le, hs2⟩
  have hs_pos : 0 < s := lt_trans (by positivity) hs1
  have hc_pos : 0 < cCirc s := by unfold cCirc; linarith [hbd.1]
  have hrat_pos : 0 < cCirc s / s := div_pos hc_pos hs_pos
  have hrat_lt : cCirc s / s < 1 := (div_lt_one hs_pos).mpr hbd.2.2.2
  have hne1 : cCirc s / s ≠ 1 := hrat_lt.ne
  have hne_neg1 : cCirc s / s ≠ -1 := by linarith
  have harc := Real.hasDerivAt_arccos (x := cCirc s / s) hne_neg1 hne1
  have hcomp : HasDerivAt betaCirc (-(1 / Real.sqrt (1 - (cCirc s / s) ^ 2)) * d) s := by
    unfold betaCirc
    exact HasDerivAt.comp (h₂ := Real.arccos) s harc hd
  refine ⟨_, ?_, hcomp⟩
  have h1r : 0 < 1 - (cCirc s / s) ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt (1 - (cCirc s / s) ^ 2) := Real.sqrt_pos.mpr h1r
  have : 0 < 1 / Real.sqrt (1 - (cCirc s / s) ^ 2) * d := by positivity
  linarith

lemma continuousOn_betaCirc :
    ContinuousOn betaCirc (Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100)) := by
  unfold betaCirc cCirc etaCirc
  intro s hs
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have hc : ContinuousAt (fun t : ℝ =>
      Real.arccos (((1 / 2 : ℝ) + Real.sqrt (1 - ((1 / 2 : ℝ) + Real.sqrt (1 - t ^ 2)) ^ 2)) / t)) s := by
    fun_prop (disch := exact hs_pos.ne')
  exact hc.continuousWithinAt

lemma continuousOn_Lseg :
    ContinuousOn Lseg (Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100)) := by
  unfold Lseg
  refine ContinuousOn.mul (continuousOn_const.mul continuousOn_id) ?_
  refine ContinuousOn.add (continuousOn_const.sub continuousOn_betaCirc) ?_
  exact Real.continuous_sin.comp_continuousOn continuousOn_betaCirc

lemma strictMonoOn_Lseg :
    StrictMonoOn Lseg (Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuousOn_Lseg
  intro s hs
  rw [interior_Icc] at hs
  obtain ⟨b', hb'_neg, hb'⟩ := hasDerivAt_betaCirc hs.1 hs.2.le
  have hβ := betaCirc_mem_Ioo ⟨hs.1.le, hs.2.le⟩
  have hs_pos : 0 < s := lt_trans (by positivity) hs.1
  have hsin_d : HasDerivAt (fun t => Real.sin (betaCirc t)) (Real.cos (betaCirc s) * b') s :=
    (Real.hasDerivAt_sin (betaCirc s)).comp s hb'
  have hinner : HasDerivAt (fun t => Real.pi - betaCirc t + Real.sin (betaCirc t))
      (0 - b' + Real.cos (betaCirc s) * b') s :=
    ((hasDerivAt_const s Real.pi).sub hb').add hsin_d
  have h2s : HasDerivAt (fun t : ℝ => 2 * t) 2 s := by
    simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
  have hL : HasDerivAt Lseg
      (2 * (Real.pi - betaCirc s + Real.sin (betaCirc s)) +
        2 * s * (0 - b' + Real.cos (betaCirc s) * b')) s := h2s.mul hinner
  rw [hL.deriv]
  have hsin_pos : 0 < Real.sin (betaCirc s) := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])
  have hcos_lt : Real.cos (betaCirc s) < 1 := by
    have hsq := Real.sin_sq_add_cos_sq (betaCirc s)
    have hcos_nn : 0 ≤ Real.cos (betaCirc s) := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).le
    nlinarith
  have hterm1 : 0 < 2 * (Real.pi - betaCirc s + Real.sin (betaCirc s)) := by
    linarith [hβ.2, Real.pi_pos]
  have hterm2 : 0 < 2 * s * (0 - b' + Real.cos (betaCirc s) * b') := by
    have h1 : 0 < (Real.cos (betaCirc s) - 1) * b' := mul_pos_of_neg_of_neg (by linarith) hb'_neg
    have : 0 - b' + Real.cos (betaCirc s) * b' = (Real.cos (betaCirc s) - 1) * b' := by ring
    rw [this]
    positivity
  linarith

/-! ### Part 4: Reusable Point-Bracketing Helper for `betaCirc` and `Lseg`/`Aseg` -/

lemma point_circ_bracket {s sq1_lo sq1_hi eta_lo eta_hi b_lo b_hi sb_lo sb_hi : ℝ}
    (hs_pos : 0 < s) (hs_le : s ≤ (89 : ℝ) / 100) (hs_ge : Real.sqrt 3 / 2 ≤ s)
    (hsq1_lo_nn : 0 ≤ sq1_lo) (hsq1_hi_nn : 0 ≤ sq1_hi)
    (hsq1_lo : sq1_lo ^ 2 < 1 - s ^ 2) (hsq1_hi : 1 - s ^ 2 < sq1_hi ^ 2)
    (heta_lo_nn : 0 ≤ eta_lo) (heta_hi_nn : 0 ≤ eta_hi)
    (heta_lo : eta_lo ^ 2 < 1 - ((1 / 2 : ℝ) + sq1_hi) ^ 2)
    (heta_hi : 1 - ((1 / 2 : ℝ) + sq1_lo) ^ 2 < eta_hi ^ 2)
    (hb_lo_nn : 0 ≤ b_lo) (hb_lo_lt_hi : b_lo < b_hi) (hb_hi_lt : b_hi < Real.pi)
    (hcos_lo : ((1 / 2 : ℝ) + eta_hi) / s < cosSum 6 b_lo)
    (hcos_hi : cosSum 7 b_hi < ((1 / 2 : ℝ) + eta_lo) / s)
    (hsb_lo_nn : 0 ≤ sb_lo) (hsb_hi_nn : 0 ≤ sb_hi)
    (hsb_lo : sb_lo ^ 2 < 1 - (((1 / 2 : ℝ) + eta_hi) / s) ^ 2)
    (hsb_hi : 1 - (((1 / 2 : ℝ) + eta_lo) / s) ^ 2 < sb_hi ^ 2) :
    ((1 / 2 : ℝ) + eta_lo) / s < cCirc s / s ∧
    cCirc s / s < ((1 / 2 : ℝ) + eta_hi) / s ∧
    b_lo < betaCirc s ∧ betaCirc s < b_hi ∧
    sb_lo < Real.sin (betaCirc s) ∧ Real.sin (betaCirc s) < sb_hi := by
  have h1s_nn : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hsq1_lt1 : sq1_lo < Real.sqrt (1 - s ^ 2) := by
    have := Real.sqrt_lt_sqrt (sq_nonneg sq1_lo) hsq1_lo
    rwa [Real.sqrt_sq hsq1_lo_nn] at this
  have hsq1_lt2 : Real.sqrt (1 - s ^ 2) < sq1_hi := by
    have := Real.sqrt_lt_sqrt h1s_nn hsq1_hi
    rwa [Real.sqrt_sq hsq1_hi_nn] at this
  have hrad_gt : 1 - ((1 / 2 : ℝ) + sq1_hi) ^ 2 < 1 - ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2 := by
    nlinarith only [hsq1_lt2, hsq1_hi_nn, Real.sqrt_nonneg (1 - s ^ 2)]
  have hrad_lt : 1 - ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2 < 1 - ((1 / 2 : ℝ) + sq1_lo) ^ 2 := by
    nlinarith only [hsq1_lt1, hsq1_lo_nn, Real.sqrt_nonneg (1 - s ^ 2)]
  have heta_gt : eta_lo < etaCirc s := by
    unfold etaCirc
    have := Real.sqrt_lt_sqrt (sq_nonneg eta_lo) (lt_trans heta_lo hrad_gt)
    rwa [Real.sqrt_sq heta_lo_nn] at this
  have heta_lt : etaCirc s < eta_hi := by
    unfold etaCirc
    have hnn : 0 ≤ 1 - ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2 := by
      linarith [sq_nonneg eta_lo, heta_lo, hrad_gt]
    have := Real.sqrt_lt_sqrt hnn (lt_trans hrad_lt heta_hi)
    rwa [Real.sqrt_sq heta_hi_nn] at this
  have hr_gt : ((1 / 2 : ℝ) + eta_lo) / s < cCirc s / s := by
    unfold cCirc; exact div_lt_div_of_pos_right (by linarith) hs_pos
  have hr_lt : cCirc s / s < ((1 / 2 : ℝ) + eta_hi) / s := by
    unfold cCirc; exact div_lt_div_of_pos_right (by linarith) hs_pos
  have hβ_mem := betaCirc_mem_Ioo ⟨hs_ge, hs_le⟩
  have hcos_β : Real.cos (betaCirc s) = cCirc s / s := by
    unfold betaCirc
    have hbd := etaCirc_bounds ⟨hs_ge, hs_le⟩
    have hc_pos : 0 < cCirc s := by unfold cCirc; linarith [hbd.1]
    exact Real.cos_arccos (by linarith [div_pos hc_pos hs_pos]) ((div_lt_one hs_pos).mpr hbd.2.2.2).le
  have hcos_b_lo_gt : Real.cos (betaCirc s) < Real.cos b_lo := by
    have ht := (cos_taylor_alt 2).2 b_lo hb_lo_nn
    rw [hcos_β]
    linarith [ht.1]
  have hb_hi_nn : 0 ≤ b_hi := le_trans hb_lo_nn hb_lo_lt_hi.le
  have hcos_b_hi_lt : Real.cos b_hi < Real.cos (betaCirc s) := by
    have ht := (cos_taylor_alt 3).1 b_hi hb_hi_nn
    rw [hcos_β]
    linarith [ht.1]
  have hb_lo_lt_pi : b_lo ≤ Real.pi := le_trans hb_lo_lt_hi.le hb_hi_lt.le
  have hb_gt : b_lo < betaCirc s := by
    by_contra hle
    have hle' : betaCirc s ≤ b_lo := not_lt.mp hle
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨hβ_mem.1.le, le_trans hβ_mem.2.le (by linarith [Real.pi_pos])⟩
      ⟨hb_lo_nn, hb_lo_lt_pi⟩ hle'
    linarith
  have hb_lt : betaCirc s < b_hi := by
    by_contra hle
    have hle' : b_hi ≤ betaCirc s := not_lt.mp hle
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨hb_hi_nn, hb_hi_lt.le⟩
      ⟨hβ_mem.1.le, le_trans hβ_mem.2.le (by linarith [Real.pi_pos])⟩ hle'
    linarith
  have hsin_eq : Real.sin (betaCirc s) = Real.sqrt (1 - (cCirc s / s) ^ 2) := by
    unfold betaCirc; exact Real.sin_arccos _
  have hrat_pos : 0 < cCirc s / s := by
    have : 0 < ((1 / 2 : ℝ) + eta_lo) / s := by positivity
    linarith
  have hsb_gt : sb_lo < Real.sin (betaCirc s) := by
    rw [hsin_eq]
    have h1 : (cCirc s / s) ^ 2 < (((1 / 2 : ℝ) + eta_hi) / s) ^ 2 := by
      nlinarith only [hr_lt, hrat_pos]
    have hlt_rad : sb_lo ^ 2 < 1 - (cCirc s / s) ^ 2 := by linarith
    have := Real.sqrt_lt_sqrt (sq_nonneg sb_lo) hlt_rad
    rwa [Real.sqrt_sq hsb_lo_nn] at this
  have hsb_lt : Real.sin (betaCirc s) < sb_hi := by
    rw [hsin_eq]
    have h1 : (((1 / 2 : ℝ) + eta_lo) / s) ^ 2 < (cCirc s / s) ^ 2 := by
      have hpos_lo : 0 < ((1 / 2 : ℝ) + eta_lo) / s := by positivity
      nlinarith only [hr_gt, hpos_lo]
    have hnn : 0 ≤ 1 - (cCirc s / s) ^ 2 := by
      have hbd := etaCirc_bounds ⟨hs_ge, hs_le⟩
      have hlt1 : cCirc s / s < 1 := (div_lt_one hs_pos).mpr hbd.2.2.2
      nlinarith only [hlt1, hrat_pos]
    have hlt_rad : 1 - (cCirc s / s) ^ 2 < sb_hi ^ 2 := by linarith
    have := Real.sqrt_lt_sqrt hnn hlt_rad
    rwa [Real.sqrt_sq hsb_hi_nn] at this
  exact ⟨hr_gt, hr_lt, hb_gt, hb_lt, hsb_gt, hsb_lt⟩

/-! ### Part 5: 8-Digit Certificate for `R_crit` (`Lseg R_crit = √3 π`) -/

private lemma Lseg_s0_lt : Lseg ((87792173 : ℝ) / 100000000) < Real.sqrt 3 * Real.pi := by
  have ⟨hpi_lo, hpi_hi⟩ := pi_tight_bounds
  have ⟨hs3_lo, _⟩ := sqrt3_tight_bounds
  have hs_ge : Real.sqrt 3 / 2 ≤ (87792173 : ℝ) / 100000000 := by
    have ⟨_, hs3_hi⟩ := sqrt3_tight_bounds; linarith
  have hbr := point_circ_bracket
    (s := (87792173 : ℝ) / 100000000)
    (sq1_lo := (478804172907 : ℝ) / 1000000000000)
    (sq1_hi := (119701043227 : ℝ) / 250000000000)
    (eta_lo := (2559980197 : ℝ) / 12500000000)
    (eta_hi := (40959683153 : ℝ) / 200000000000)
    (b_lo := (798517961 : ℝ) / 1250000000)
    (b_hi := (6388143693 : ℝ) / 10000000000)
    (sb_lo := (596244032289 : ℝ) / 1000000000000)
    (sb_hi := (298122016149 : ℝ) / 500000000000)
    (by norm_num) (by norm_num) hs_ge
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [cosSum, Nat.factorial])
    (by norm_num [cosSum, Nat.factorial])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Lseg
  have h1 : 2 * ((87792173 : ℝ) / 100000000) *
      (Real.pi - betaCirc ((87792173 : ℝ) / 100000000) +
        Real.sin (betaCirc ((87792173 : ℝ) / 100000000))) <
      2 * ((87792173 : ℝ) / 100000000) *
      ((3141592653591 : ℝ) / 1000000000000 - (798517961 : ℝ) / 1250000000 +
        (298122016149 : ℝ) / 500000000000) := by
    nlinarith [hbr.2.2.1, hbr.2.2.2.2.2]
  have h2 : 2 * ((87792173 : ℝ) / 100000000) *
      ((3141592653591 : ℝ) / 1000000000000 - (798517961 : ℝ) / 1250000000 +
        (298122016149 : ℝ) / 500000000000) <
      ((108253175473 : ℝ) / 62500000000) * ((785398163397 : ℝ) / 250000000000) := by norm_num
  have h3 : ((108253175473 : ℝ) / 62500000000) * ((785398163397 : ℝ) / 250000000000) <
      Real.sqrt 3 * Real.pi := mul_lt_mul'' hs3_lo hpi_lo (by norm_num) (by norm_num)
  linarith

private lemma Lseg_s1_gt : Real.sqrt 3 * Real.pi < Lseg ((87792174 : ℝ) / 100000000) := by
  have ⟨hpi_lo, hpi_hi⟩ := pi_tight_bounds
  have ⟨_, hs3_hi⟩ := sqrt3_tight_bounds
  have hs_ge : Real.sqrt 3 / 2 ≤ (87792174 : ℝ) / 100000000 := by linarith
  have hbr := point_circ_bracket
    (s := (87792174 : ℝ) / 100000000)
    (sq1_lo := (478804154571 : ℝ) / 1000000000000)
    (sq1_hi := (119701038643 : ℝ) / 250000000000)
    (eta_lo := (102399251697 : ℝ) / 500000000000)
    (eta_hi := (1023992517 : ℝ) / 5000000000)
    (b_lo := (6388142167 : ℝ) / 10000000000)
    (b_hi := (1597035543 : ℝ) / 2500000000)
    (sb_lo := (596243910199 : ℝ) / 1000000000000)
    (sb_hi := (596243910209 : ℝ) / 1000000000000)
    (by norm_num) (by norm_num) hs_ge
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [cosSum, Nat.factorial])
    (by norm_num [cosSum, Nat.factorial])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Lseg
  have h1 : 2 * ((87792174 : ℝ) / 100000000) *
      ((785398163397 : ℝ) / 250000000000 - (1597035543 : ℝ) / 2500000000 +
        (596243910199 : ℝ) / 1000000000000) <
      2 * ((87792174 : ℝ) / 100000000) *
      (Real.pi - betaCirc ((87792174 : ℝ) / 100000000) +
        Real.sin (betaCirc ((87792174 : ℝ) / 100000000))) := by
    nlinarith [hbr.2.2.2.1, hbr.2.2.2.2.1]
  have h2 : ((1732050807569 : ℝ) / 1000000000000) * ((3141592653591 : ℝ) / 1000000000000) <
      2 * ((87792174 : ℝ) / 100000000) *
      ((785398163397 : ℝ) / 250000000000 - (1597035543 : ℝ) / 2500000000 +
        (596243910199 : ℝ) / 1000000000000) := by norm_num
  have h3 : Real.sqrt 3 * Real.pi <
      ((1732050807569 : ℝ) / 1000000000000) * ((3141592653591 : ℝ) / 1000000000000) :=
    mul_lt_mul'' hs3_hi hpi_hi (Real.sqrt_nonneg _) Real.pi_pos.le
  linarith

/-! ### Part 6: `LsegAt` Derivative and Uniform Slice Ceiling -/

lemma hasDerivAt_LsegAt {s xp : ℝ} (hs : 0 < s) (hxp : xp ∈ Set.Ioo (-s) 0) :
    HasDerivAt (LsegAt s) (-2 * Real.tan (Real.arccos (-xp / s) / 2)) xp ∧
    -2 ≤ -2 * Real.tan (Real.arccos (-xp / s) / 2) ∧
    -2 * Real.tan (Real.arccos (-xp / s) / 2) ≤ 0 := by
  have hrat_pos : 0 < -xp / s := div_pos (by linarith [hxp.2]) hs
  have hrat_lt : -xp / s < 1 := (div_lt_one hs).mpr (by linarith [hxp.1])
  set β := Real.arccos (-xp / s)
  have hβ_pos : 0 < β := Real.arccos_pos.mpr hrat_lt
  have hβ_lt : β < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hrat_pos
  have hsin_eq : Real.sin β = Real.sqrt (1 - (-xp / s) ^ 2) := Real.sin_arccos _
  have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith [Real.pi_pos])
  have harg : HasDerivAt (fun t : ℝ => -t / s) (-1 / s) xp := by
    simpa using (hasDerivAt_id' xp).neg.div_const s
  have harc : HasDerivAt (fun t : ℝ => Real.arccos (-t / s))
      (-(1 / Real.sqrt (1 - (-xp / s) ^ 2)) * (-1 / s)) xp :=
    HasDerivAt.comp (h₂ := Real.arccos) xp (Real.hasDerivAt_arccos (x := -xp / s) (by linarith) hrat_lt.ne) harg
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.arccos (-t / s)))
      (Real.cos β * (-(1 / Real.sqrt (1 - (-xp / s) ^ 2)) * (-1 / s))) xp :=
    HasDerivAt.comp (h₂ := Real.sin) xp (Real.hasDerivAt_sin β) harc
  have hinner : HasDerivAt
      (fun t : ℝ => Real.pi - Real.arccos (-t / s) + Real.sin (Real.arccos (-t / s)))
      (0 - (-(1 / Real.sqrt (1 - (-xp / s) ^ 2)) * (-1 / s)) +
        Real.cos β * (-(1 / Real.sqrt (1 - (-xp / s) ^ 2)) * (-1 / s))) xp :=
    ((hasDerivAt_const xp Real.pi).sub harc).add hsin
  have hL : HasDerivAt (LsegAt s)
      (2 * s * (0 - (-(1 / Real.sqrt (1 - (-xp / s) ^ 2)) * (-1 / s)) +
        Real.cos β * (-(1 / Real.sqrt (1 - (-xp / s) ^ 2)) * (-1 / s)))) xp :=
    hinner.const_mul (2 * s)
  have hderiv_eq : 2 * s * (0 - (-(1 / Real.sqrt (1 - (-xp / s) ^ 2)) * (-1 / s)) +
      Real.cos β * (-(1 / Real.sqrt (1 - (-xp / s) ^ 2)) * (-1 / s))) =
      -2 * Real.tan (β / 2) := by
    rw [← hsin_eq]
    have hcos_half : Real.cos (β / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
    have hsin_half : Real.sin (β / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
    have hcos2 : Real.cos β = 1 - 2 * (Real.sin (β / 2)) ^ 2 := by
      have := Real.cos_two_mul' (β / 2)
      have hsq := Real.sin_sq_add_cos_sq (β / 2)
      rw [show 2 * (β / 2) = β by ring] at this
      linarith
    have hsin2 : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
      have := Real.sin_two_mul (β / 2)
      rw [show 2 * (β / 2) = β by ring] at this
      exact this
    rw [Real.tan_eq_sin_div_cos, hcos2, hsin2]
    field_simp [hs.ne', hcos_half, hsin_half]
    ring
  have htan_pos : 0 < Real.tan (β / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    have hs1 : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hc1 : 0 < Real.cos (β / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    exact div_pos hs1 hc1
  have htan_lt : Real.tan (β / 2) < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  exact ⟨hL.congr_deriv hderiv_eq, by linarith, by linarith⟩

lemma uniform_slice_ceiling {R δ₂ s : ℝ}
    (_hR0 : 0 < R) (hR_lt : R < (89 : ℝ) / 100)
    (hδ0 : 0 < δ₂) (hδ_lt : δ₂ < (1 / 2 : ℝ))
    (hs0 : 0 < s) (hs_le : s ≤ R) :
    etaCircExt s + δ₂ ≤ 1 ∧
    Real.sqrt (1 - (etaCircExt s + δ₂) ^ 2) - Real.sqrt (1 - s ^ 2) ≤
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * δ₂ ^ 2 := by
  by_cases hle : s ≤ Real.sqrt 3 / 2
  · simp only [etaCircExt, hle, ↓reduceIte, zero_add]
    refine ⟨by linarith, ?_⟩
    have hs_sq : s ^ 2 ≤ (3 : ℝ) / 4 := by
      have hsq : (Real.sqrt 3 / 2) ^ 2 = (3 : ℝ) / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - s ^ 2) := by
      have := Real.sqrt_le_sqrt (show ((1 / 2 : ℝ)) ^ 2 ≤ 1 - s ^ 2 by linarith)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hδ_sq : Real.sqrt (1 - δ₂ ^ 2) ≤ 1 - (1 / 2 : ℝ) * δ₂ ^ 2 := by
      have h1 : 1 - δ₂ ^ 2 ≤ (1 - (1 / 2 : ℝ) * δ₂ ^ 2) ^ 2 := by nlinarith
      have h2 : 0 ≤ 1 - (1 / 2 : ℝ) * δ₂ ^ 2 := by nlinarith
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq h2] at this
    linarith
  · simp only [etaCircExt, hle, ↓reduceIte]
    have hs_gt : Real.sqrt 3 / 2 < s := not_le.mp hle
    have hs_lt89 : s ≤ (89 : ℝ) / 100 := le_trans hs_le hR_lt.le
    have hbd := etaCirc_bounds ⟨hs_gt.le, hs_lt89⟩
    set η := etaCirc s
    have hη_nn : 0 ≤ η := hbd.1
    have hη_lt : η < (3 : ℝ) / 10 := hbd.2.1
    have hsum_le : η + δ₂ ≤ 1 := by linarith
    refine ⟨hsum_le, ?_⟩
    have h1s_nn : 0 ≤ 1 - s ^ 2 := by nlinarith
    have hη_sq : η ^ 2 = 1 - ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2 := by
      unfold η etaCirc
      have hrad_nn : 0 ≤ 1 - ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2 := by
        have h1s_lt : 1 - s ^ 2 < (1 / 2 : ℝ) ^ 2 := by
          have hsq : (Real.sqrt 3 / 2) ^ 2 = (3 : ℝ) / 4 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          have hnn : 0 ≤ Real.sqrt 3 / 2 := by positivity
          nlinarith only [hs_gt, hsq, hnn]
        have hsq1_lt : Real.sqrt (1 - s ^ 2) < (1 / 2 : ℝ) := by
          have := Real.sqrt_lt_sqrt h1s_nn h1s_lt
          rwa [Real.sqrt_sq (by norm_num)] at this
        have hsq1_nn : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
        nlinarith only [hsq1_lt, hsq1_nn]
      exact Real.sq_sqrt hrad_nn
    have hsqη : Real.sqrt (1 - η ^ 2) = (1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2) := by
      have : 1 - η ^ 2 = ((1 / 2 : ℝ) + Real.sqrt (1 - s ^ 2)) ^ 2 := by linarith
      rw [this, Real.sqrt_sq (by positivity)]
    set A := Real.sqrt (1 - η ^ 2)
    set B := Real.sqrt (1 - (η + δ₂) ^ 2)
    have hA_le1 : A ≤ 1 := by
      have := Real.sqrt_le_sqrt (show 1 - η ^ 2 ≤ 1 ^ 2 by nlinarith only [sq_nonneg η])
      rwa [Real.sqrt_sq zero_le_one] at this
    have hB_le1 : B ≤ 1 := by
      have := Real.sqrt_le_sqrt (show 1 - (η + δ₂) ^ 2 ≤ 1 ^ 2 by nlinarith only [sq_nonneg (η + δ₂)])
      rwa [Real.sqrt_sq zero_le_one] at this
    have hA_pos : 0 < A := by rw [hsqη]; positivity
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hA2 : A ^ 2 = 1 - η ^ 2 := Real.sq_sqrt (by nlinarith only [hη_nn, hη_lt])
    have hB2 : B ^ 2 = 1 - (η + δ₂) ^ 2 := Real.sq_sqrt (by nlinarith only [hη_nn, hδ0, hsum_le])
    have hdiff_prod : (A - B) * (A + B) = 2 * η * δ₂ + δ₂ ^ 2 := by
      calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
        _ = (1 - η ^ 2) - (1 - (η + δ₂) ^ 2) := by rw [hA2, hB2]
        _ = 2 * η * δ₂ + δ₂ ^ 2 := by ring
    have hAB_pos : 0 < A + B := by linarith
    have hAB_le2 : A + B ≤ 2 := by linarith
    have hA_sub_B : (1 / 2 : ℝ) * δ₂ ^ 2 ≤ A - B := by
      have h1 : (1 / 2 : ℝ) * δ₂ ^ 2 * (A + B) ≤ 2 * η * δ₂ + δ₂ ^ 2 := by
        nlinarith only [hAB_le2, hη_nn, hδ0]
      nlinarith only [h1, hdiff_prod, hAB_pos]
    linarith [hsqη]

/-! ### Part 7: Main Theorems (`C15` and `C16`) -/

/-- Theorem 1.4, Step 1 & Case 2 (`C15`): Strict monotonicity of `L_seg`, unique root
`R_crit ∈ (0.87792173, 0.87792174) > √3/2`, exact perimeter derivative, and uniform slice ceiling. -/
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
  have ⟨_, hs3_hi⟩ := sqrt3_tight_bounds
  have hs0_gt : Real.sqrt 3 / 2 < (87792173 : ℝ) / 100000000 := by linarith
  have hs1_lt : (87792174 : ℝ) / 100000000 < (89 : ℝ) / 100 := by norm_num
  have hsub : Set.Icc ((87792173 : ℝ) / 100000000) ((87792174 : ℝ) / 100000000) ⊆
      Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100) :=
    fun t ht => ⟨le_trans hs0_gt.le ht.1, le_trans ht.2 hs1_lt.le⟩
  have hcont_sub := continuousOn_Lseg.mono hsub
  have hivt := intermediate_value_Icc (by norm_num : (87792173 : ℝ) / 100000000 ≤ (87792174 : ℝ) / 100000000) hcont_sub
  obtain ⟨R0, hR0_mem, hR0_eq⟩ := hivt ⟨Lseg_s0_lt.le, Lseg_s1_gt.le⟩
  have hR0_ioo : R0 ∈ Set.Ioo (Real.sqrt 3 / 2) ((89 : ℝ) / 100) :=
    ⟨lt_of_lt_of_le hs0_gt hR0_mem.1, lt_of_le_of_lt hR0_mem.2 hs1_lt⟩
  refine ⟨fun _ hs => etaCirc_bounds hs, strictMonoOn_Lseg, ?_, ?_,
    fun _ hs _ hxp => hasDerivAt_LsegAt hs hxp,
    fun _ _ hR0 hR_lt hδ0 hδ_lt _ hs => uniform_slice_ceiling hR0 hR_lt hδ0 hδ_lt hs.1 hs.2⟩
  · refine ⟨R0, ⟨hR0_ioo, hR0_eq⟩, fun R' ⟨hR'_ioo, hR'_eq⟩ => ?_⟩
    exact strictMonoOn_Lseg.injOn ⟨hR'_ioo.1.le, hR'_ioo.2.le⟩
      ⟨hR0_ioo.1.le, hR0_ioo.2.le⟩ (hR'_eq.trans hR0_eq.symm)
  · intro R_crit hRc_ioo hRc_eq
    refine ⟨hRc_ioo.1, ?_, ?_⟩
    · by_contra hle
      have := strictMonoOn_Lseg.monotoneOn ⟨hRc_ioo.1.le, hRc_ioo.2.le⟩
        ⟨hs0_gt.le, by norm_num⟩ (not_lt.mp hle)
      linarith [Lseg_s0_lt]
    · by_contra hle
      have := strictMonoOn_Lseg.monotoneOn ⟨by linarith, hs1_lt.le⟩
        ⟨hRc_ioo.1.le, hRc_ioo.2.le⟩ (not_lt.mp hle)
      linarith [Lseg_s1_gt]

/-- Theorem 1.4 (`C16`): Circumradius existence breaking past `√3/2` given the slice-adapted
bridge. -/
theorem thm_1_4_circumradius_existence (Ω : Set (ℝ × ℝ)) (R R_crit : ℝ)
    (hR_crit_mem : R_crit ∈ Set.Ioo (Real.sqrt 3 / 2) ((89 : ℝ) / 100))
    (hR_crit_eq : Lseg R_crit = Real.sqrt 3 * Real.pi)
    (hR_pos : 0 < R) (hR_lt : R < R_crit)
    (hBridge : CircumradiusExistenceBridgeProp Ω R) :
    HasClassicalCMC1 Ω := by
  have hR_lt89 : R < (89 : ℝ) / 100 := lt_trans hR_lt hR_crit_mem.2
  set m := max R (Real.sqrt 3 / 2)
  have hm_lt : m < R_crit := max_lt hR_lt hR_crit_mem.1
  have hm_mem : m ∈ Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100) :=
    ⟨le_max_right _ _, le_trans hm_lt.le hR_crit_mem.2.le⟩
  have hL_lt : Lseg m < Real.sqrt 3 * Real.pi := by
    rw [← hR_crit_eq]
    exact strictMonoOn_Lseg hm_mem ⟨hR_crit_mem.1.le, hR_crit_mem.2.le⟩ hm_lt
  set ε₀ := (Real.sqrt 3 * Real.pi - Lseg m) / 2
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
  set δ₂ := min (ε₀ / 2) ((1 : ℝ) / 4)
  have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (by norm_num)
  have hδ₂_lt : δ₂ < (1 / 2 : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine hBridge hR_pos hR_lt89 ⟨ε₀, hε₀_pos, δ₂, hδ₂_pos, ?_, ?_⟩
  · dsimp [ε₀, m]; linarith
  · intro s hs0 hsR
    exact uniform_slice_ceiling hR_pos hR_lt89 hδ₂_pos hδ₂_lt hs0 hsR

end LopezCMC.Proofs
