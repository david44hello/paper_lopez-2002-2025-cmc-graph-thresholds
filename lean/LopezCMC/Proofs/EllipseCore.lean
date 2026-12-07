module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.NearDisk
import LopezCMC.Proofs.PositiveKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Track A, `C02`: Ellipse Geometry, Flux Deficit, and Overhang Constants (Theorem 1.1(1))

Proves `thm_1_1_ellipse_core_proved`:
- Exact area `polarArea (ellipseRadius ε) = π (1 - ε²) < π` for all `ε ∈ (0, 1)`;
- Fourth-order perimeter and flux asymptotics
  `polarPerim (ellipseRadius ε) = 2π (1 + ε²/4) + O(ε⁴)` and
  `polarPerim (ellipseRadius ε) - 2 polarArea (ellipseRadius ε) = (5/2) π ε² + O(ε⁴)`;
- `deltaCrit (fun θ => cos (2 θ)) = 15/8` and `√(11/8) - 3/2 < 0`.
-/

namespace LopezCMC.Proofs

open LopezCMC

/-! ### Exact Algebraic Simplification of `ellipseRadius` and Its Derivative -/

/-- Quadratic denominator `Q(ε, θ) = 1 + ε² - 2 ε cos(2θ)` in the polar representation of `E_ε`. -/
private noncomputable def ellipseQ (ε θ : ℝ) : ℝ :=
  1 + ε ^ 2 - 2 * ε * Real.cos (2 * θ)

private lemma ellipseQ_ge_sq {ε : ℝ} (hε0 : 0 ≤ ε) (θ : ℝ) :
    (1 - ε) ^ 2 ≤ ellipseQ ε θ := by
  unfold ellipseQ
  have hc : Real.cos (2 * θ) ≤ 1 := Real.cos_le_one _
  nlinarith

private lemma ellipseDenom_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (θ : ℝ) :
    (Real.cos θ) ^ 2 / (1 + ε) ^ 2 + (Real.sin θ) ^ 2 / (1 - ε) ^ 2 =
      ellipseQ ε θ / (1 - ε ^ 2) ^ 2 := by
  have ha : (1 + ε) ≠ 0 := by linarith
  have hb : (1 - ε) ≠ 0 := by linarith
  have hab : (1 - ε ^ 2) ≠ 0 := by nlinarith
  unfold ellipseQ
  have hcos2 : Real.cos (2 * θ) = (Real.cos θ) ^ 2 - (Real.sin θ) ^ 2 := by
    rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq θ]; ring
  have hsin2 : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [hcos2, hsin2]
  field_simp [ha, hb, hab]
  ring

private lemma ellipseRadius_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (θ : ℝ) :
    ellipseRadius ε θ = (1 - ε ^ 2) / Real.sqrt (ellipseQ ε θ) := by
  unfold ellipseRadius
  rw [ellipseDenom_eq hε0 hε1 θ]
  have hQ : 0 < ellipseQ ε θ := lt_of_lt_of_le (by nlinarith) (ellipseQ_ge_sq (le_of_lt hε0) θ)
  have h1 : 0 < 1 - ε ^ 2 := by nlinarith
  rw [Real.sqrt_div (le_of_lt hQ), Real.sqrt_sq (le_of_lt h1)]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hQ), ne_of_gt h1]

private lemma ellipseRadius_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (θ : ℝ) :
    (ellipseRadius ε θ) ^ 2 =
      1 / ((Real.cos θ) ^ 2 / (1 + ε) ^ 2 + (Real.sin θ) ^ 2 / (1 - ε) ^ 2) := by
  unfold ellipseRadius
  have hD : 0 < (Real.cos θ) ^ 2 / (1 + ε) ^ 2 + (Real.sin θ) ^ 2 / (1 - ε) ^ 2 := by
    rw [ellipseDenom_eq hε0 hε1 θ]
    have hQ : 0 < ellipseQ ε θ := lt_of_lt_of_le (by nlinarith) (ellipseQ_ge_sq (le_of_lt hε0) θ)
    have h1 : 0 < (1 - ε ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
    exact div_pos hQ h1
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hD)]

private lemma hasDerivAt_ellipseRadius {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (θ : ℝ) :
    HasDerivAt (ellipseRadius ε)
      (-2 * ε * (1 - ε ^ 2) * Real.sin (2 * θ) / (Real.sqrt (ellipseQ ε θ)) ^ 3) θ := by
  have hfun : ellipseRadius ε = fun t => (1 - ε ^ 2) / Real.sqrt (ellipseQ ε t) :=
    funext (ellipseRadius_eq hε0 hε1)
  rw [hfun]
  have hQpos : 0 < ellipseQ ε θ := lt_of_lt_of_le (by nlinarith) (ellipseQ_ge_sq (le_of_lt hε0) θ)
  have hQderiv : HasDerivAt (ellipseQ ε) (4 * ε * Real.sin (2 * θ)) θ := by
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (2 * t)) (-Real.sin (2 * θ) * 2) θ :=
      (Real.hasDerivAt_cos (2 * θ)).comp θ h2
    have hmul : HasDerivAt (fun t : ℝ => 2 * ε * Real.cos (2 * t))
        (2 * ε * (-Real.sin (2 * θ) * 2)) θ := hcos.const_mul (2 * ε)
    have hsub := (hasDerivAt_const θ (1 + ε ^ 2)).sub hmul
    have hfunQ : ellipseQ ε = fun t => (1 + ε ^ 2) - 2 * ε * Real.cos (2 * t) := rfl
    rw [hfunQ]
    convert hsub using 1
    ring
  have hsqrt : HasDerivAt (fun t => Real.sqrt (ellipseQ ε t))
      (4 * ε * Real.sin (2 * θ) / (2 * Real.sqrt (ellipseQ ε θ))) θ := by
    have hrp := hQderiv.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hQpos))
    have hfun_eq : (fun t => Real.sqrt (ellipseQ ε t)) = fun t => (ellipseQ ε t) ^ ((1 : ℝ) / 2) :=
      funext fun t => Real.sqrt_eq_rpow _
    rw [hfun_eq]
    convert hrp using 1
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hQpos),
        ← Real.sqrt_eq_rpow]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hQpos)]
  have hdiv := (hasDerivAt_const θ (1 - ε ^ 2)).div hsqrt (ne_of_gt (Real.sqrt_pos.mpr hQpos))
  convert hdiv using 1
  have hs0 : Real.sqrt (ellipseQ ε θ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hQpos)
  field_simp [hs0]
  ring

private lemma ellipse_ds_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (θ : ℝ) :
    (ellipseRadius ε θ) ^ 2 + (deriv (ellipseRadius ε) θ) ^ 2 =
      (1 - ε ^ 2) ^ 2 *
        (1 + 6 * ε ^ 2 + ε ^ 4 - 4 * ε * (1 + ε ^ 2) * Real.cos (2 * θ)) /
        (ellipseQ ε θ) ^ 3 := by
  rw [ellipseRadius_eq hε0 hε1 θ, (hasDerivAt_ellipseRadius hε0 hε1 θ).deriv]
  have hQpos : 0 < ellipseQ ε θ := lt_of_lt_of_le (by nlinarith) (ellipseQ_ge_sq (le_of_lt hε0) θ)
  have hsq : (Real.sqrt (ellipseQ ε θ)) ^ 2 = ellipseQ ε θ := Real.sq_sqrt (le_of_lt hQpos)
  have hpow6 : (Real.sqrt (ellipseQ ε θ)) ^ 6 = (ellipseQ ε θ) ^ 3 := by
    calc (Real.sqrt (ellipseQ ε θ)) ^ 6
        = ((Real.sqrt (ellipseQ ε θ)) ^ 2) ^ 3 := by ring
      _ = (ellipseQ ε θ) ^ 3 := by rw [hsq]
  have hsin2 : (Real.sin (2 * θ)) ^ 2 = 1 - (Real.cos (2 * θ)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * θ)]
  rw [div_pow, div_pow, ← pow_mul]
  change (1 - ε ^ 2) ^ 2 / Real.sqrt (ellipseQ ε θ) ^ 2 +
      (-2 * ε * (1 - ε ^ 2) * Real.sin (2 * θ)) ^ 2 / Real.sqrt (ellipseQ ε θ) ^ 6 = _
  rw [hsq, hpow6]
  have hQ0 : ellipseQ ε θ ≠ 0 := ne_of_gt hQpos
  field_simp [hQ0]
  unfold ellipseQ
  rw [hsin2]
  ring

/-! ### Exact Polar Area of the Ellipse `E_ε` -/

/-- Exact quadrant integral `∫₀^{π/2} (cos²θ / a² + sin²θ / b²)⁻¹ dθ = (π/2) a b`. -/
private lemma integral_ellipse_quadrant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      1 / ((Real.cos θ) ^ 2 / a ^ 2 + (Real.sin θ) ^ 2 / b ^ 2) = (Real.pi / 2) * (a * b) := by
  let g : ℝ → ℝ := fun θ => 1 / ((Real.cos θ) ^ 2 / a ^ 2 + (Real.sin θ) ^ 2 / b ^ 2)
  have hDpos : ∀ θ : ℝ, 0 < (Real.cos θ) ^ 2 / a ^ 2 + (Real.sin θ) ^ 2 / b ^ 2 := by
    intro θ
    have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have h1 : 0 ≤ (Real.cos θ) ^ 2 / a ^ 2 := by positivity
    have h2 : 0 ≤ (Real.sin θ) ^ 2 / b ^ 2 := by positivity
    by_contra h
    push Not at h
    have hc0 : (Real.cos θ) ^ 2 / a ^ 2 = 0 := le_antisymm (by linarith) h1
    have hs0 : (Real.sin θ) ^ 2 / b ^ 2 = 0 := le_antisymm (by linarith) h2
    have hc : (Real.cos θ) ^ 2 = 0 := (div_eq_zero_iff.mp hc0).resolve_right (by positivity)
    have hs : (Real.sin θ) ^ 2 = 0 := (div_eq_zero_iff.mp hs0).resolve_right (by positivity)
    linarith
  have hg_cont : Continuous g := by
    refine continuous_const.div ?_ (fun θ => ne_of_gt (hDpos θ))
    exact ((Real.continuous_cos.pow 2).div_const _).add ((Real.continuous_sin.pow 2).div_const _)
  -- Antiderivative `F(t) = a * b * arctan ((a / b) * tan t)` on `[0, t]` for `t ∈ (0, π/2)`.
  have hFTC : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ∫ θ in (0 : ℝ)..t, g θ = a * b * Real.arctan ((a / b) * Real.tan t) := by
    intro t ht
    let F : ℝ → ℝ := fun θ => a * b * Real.arctan ((a / b) * Real.tan θ)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (g θ) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le (le_of_lt ht.1)] at hθ
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], lt_of_le_of_lt hθ.2 ht.2⟩
      have hcos0 : Real.cos θ ≠ 0 := ne_of_gt hcos_pos
      have htan : HasDerivAt Real.tan (1 / (Real.cos θ) ^ 2) θ := Real.hasDerivAt_tan hcos0
      have hmul : HasDerivAt (fun x => (a / b) * Real.tan x) ((a / b) * (1 / (Real.cos θ) ^ 2)) θ :=
        htan.const_mul (a / b)
      have hatan := (Real.hasDerivAt_arctan ((a / b) * Real.tan θ)).comp θ hmul
      have hF := hatan.const_mul (a * b)
      change HasDerivAt (fun y => a * b * (Real.arctan ∘ fun x => a / b * Real.tan x) y) (g θ) θ
      convert hF using 1
      change 1 / ((Real.cos θ) ^ 2 / a ^ 2 + (Real.sin θ) ^ 2 / b ^ 2) = _
      rw [Real.tan_eq_sin_div_cos]
      have ha0 : a ≠ 0 := ne_of_gt ha
      have hb0 : b ≠ 0 := ne_of_gt hb
      field_simp [ha0, hb0, hcos0]
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 t)
    have hF0 : F 0 = 0 := by simp [F]
    rw [heq, hF0, sub_zero]
  -- Pass to the limit `t → (π/2)⁻`.
  have h_lhs : Filter.Tendsto (fun t => ∫ θ in (0 : ℝ)..t, g θ)
      (nhdsWithin (Real.pi / 2) (Set.Ioo 0 (Real.pi / 2)))
      (nhds (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ)) := by
    have hcont_int : Continuous (fun t => ∫ θ in (0 : ℝ)..t, g θ) :=
      intervalIntegral.continuous_primitive (fun u v => hg_cont.intervalIntegrable u v) 0
    exact (hcont_int.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
  have h_tan : Filter.Tendsto Real.tan
      (nhdsWithin (Real.pi / 2) (Set.Ioo 0 (Real.pi / 2))) Filter.atTop := by
    have hsin : Filter.Tendsto Real.sin
        (nhdsWithin (Real.pi / 2) (Set.Ioo 0 (Real.pi / 2))) (nhds 1) := by
      have h1 := (Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) (Real.pi / 2)))
      simpa [Real.sin_pi_div_two] using h1
    have hcos : Filter.Tendsto Real.cos
        (nhdsWithin (Real.pi / 2) (Set.Ioo 0 (Real.pi / 2))) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 := (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) (Real.pi / 2)))
        simpa [Real.cos_pi_div_two] using h1
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
    have hinv : Filter.Tendsto (fun t => (Real.cos t)⁻¹)
        (nhdsWithin (Real.pi / 2) (Set.Ioo 0 (Real.pi / 2))) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp hcos
    have hmul : Filter.Tendsto (fun t => Real.sin t * (Real.cos t)⁻¹)
        (nhdsWithin (Real.pi / 2) (Set.Ioo 0 (Real.pi / 2))) Filter.atTop :=
      Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hsin hinv
    refine hmul.congr fun t => ?_
    rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  have h_rhs : Filter.Tendsto (fun t => a * b * Real.arctan ((a / b) * Real.tan t))
      (nhdsWithin (Real.pi / 2) (Set.Ioo 0 (Real.pi / 2)))
      (nhds ((Real.pi / 2) * (a * b))) := by
    have hscaled : Filter.Tendsto (fun t => (a / b) * Real.tan t)
        (nhdsWithin (Real.pi / 2) (Set.Ioo 0 (Real.pi / 2))) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (div_pos ha hb) h_tan
    have hatan : Filter.Tendsto (fun t => Real.arctan ((a / b) * Real.tan t))
        (nhdsWithin (Real.pi / 2) (Set.Ioo 0 (Real.pi / 2))) (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hscaled
    simpa [mul_comm] using hatan.const_mul (a * b)
  have h_eq_ev : (fun t => ∫ θ in (0 : ℝ)..t, g θ) =ᶠ[nhdsWithin (Real.pi / 2) (Set.Ioo 0 (Real.pi / 2))]
      (fun t => a * b * Real.arctan ((a / b) * Real.tan t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hFTC t ht
  have hneBot : Filter.NeBot (nhdsWithin (Real.pi / 2) (Set.Ioo 0 (Real.pi / 2))) := by
    have hmem : Real.pi / 2 ∈ closure (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
      rw [closure_Ioo (ne_of_lt (by positivity : (0 : ℝ) < Real.pi / 2))]
      exact ⟨by positivity, le_rfl⟩
    exact mem_closure_iff_nhdsWithin_neBot.mp hmem
  exact tendsto_nhds_unique (h_lhs.congr' h_eq_ev) h_rhs

/-- Exact polar area `|E_ε| = π (1 - ε²)` for every `ε ∈ (0, 1)`. -/
lemma polarArea_ellipse {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    polarArea (ellipseRadius ε) = Real.pi * (1 - ε ^ 2) := by
  unfold polarArea
  have hsq : (fun θ => (ellipseRadius ε θ) ^ 2) =
      fun θ => 1 / ((Real.cos θ) ^ 2 / (1 + ε) ^ 2 + (Real.sin θ) ^ 2 / (1 - ε) ^ 2) :=
    funext (ellipseRadius_sq hε0 hε1)
  rw [hsq]
  let g : ℝ → ℝ := fun θ => 1 / ((Real.cos θ) ^ 2 / (1 + ε) ^ 2 + (Real.sin θ) ^ 2 / (1 - ε) ^ 2)
  have hg_cont : Continuous g := by
    have hD : ∀ θ, 0 < (Real.cos θ) ^ 2 / (1 + ε) ^ 2 + (Real.sin θ) ^ 2 / (1 - ε) ^ 2 := by
      intro θ
      rw [ellipseDenom_eq hε0 hε1 θ]
      exact div_pos (lt_of_lt_of_le (by nlinarith) (ellipseQ_ge_sq (le_of_lt hε0) θ))
        (sq_pos_of_pos (by nlinarith))
    refine continuous_const.div ?_ (fun θ => ne_of_gt (hD θ))
    exact ((Real.continuous_cos.pow 2).div_const _).add ((Real.continuous_sin.pow 2).div_const _)
  have hg_pi : ∀ θ, g (θ + Real.pi) = g θ := by
    intro θ; simp [g, Real.cos_add_pi, Real.sin_add_pi]
  have hg_refl : ∀ θ, g (Real.pi - θ) = g θ := by
    intro θ; simp [g, Real.cos_pi_sub, Real.sin_pi_sub]
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      (∫ θ in (0 : ℝ)..Real.pi, g θ) + (∫ θ in Real.pi..(2 * Real.pi), g θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 Real.pi)
      (hg_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hcomp := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
    simp only [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
    rw [← hcomp]
    congr 1; funext θ; exact hg_pi θ
  have h3 : ∫ θ in (0 : ℝ)..Real.pi, g θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) + (∫ θ in (Real.pi / 2)..Real.pi, g θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (Real.pi / 2))
      (hg_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have h4 : ∫ θ in (Real.pi / 2)..Real.pi, g θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
    have hsub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_zero, hsub] at hcomp
    rw [← hcomp]
    congr 1; funext θ; exact hg_refl θ
  have hq : ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ = (Real.pi / 2) * ((1 + ε) * (1 - ε)) :=
    integral_ellipse_quadrant (by linarith) (by linarith)
  change (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = _
  rw [h1, h2, h3, h4, hq]
  ring

/-! ### Fourth-Order Perimeter Asymptotics of `E_ε` -/

/-- Third-order trigonometric polynomial matching `√(r_ε² + (r_ε')²)` up to `O(ε⁴)`:
`P(ε, θ) = 1 + ε cos(2θ) + (ε²/2)(1 - cos²(2θ)) + (15 ε³/2)(cos(2θ) - cos³(2θ))`. -/
private noncomputable def ellipsePerimApprox (ε θ : ℝ) : ℝ :=
  let c := Real.cos (2 * θ)
  1 + ε * c + ε ^ 2 * ((1 - c ^ 2) / 2) + ε ^ 3 * ((15 / 2 : ℝ) * (c - c ^ 3))

private lemma integral_ellipsePerimApprox (ε : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ellipsePerimApprox ε θ =
      2 * Real.pi * (1 + ε ^ 2 / 4) := by
  have hrewrite : (fun θ => ellipsePerimApprox ε θ) = fun θ =>
      (1 + ε ^ 2 / 4) +
      (ε + (15 / 8 : ℝ) * ε ^ 3) * Real.cos ((2 : ℕ) * θ) +
      (-(ε ^ 2 / 4)) * Real.cos ((4 : ℕ) * θ) +
      (-((15 / 8 : ℝ) * ε ^ 3)) * Real.cos ((6 : ℕ) * θ) := by
    funext θ
    unfold ellipsePerimApprox
    have h4 : Real.cos ((4 : ℕ) * θ) = 2 * (Real.cos (2 * θ)) ^ 2 - 1 := by
      push_cast
      rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    have h6 : Real.cos ((6 : ℕ) * θ) = 4 * (Real.cos (2 * θ)) ^ 3 - 3 * Real.cos (2 * θ) := by
      push_cast
      rw [show (6 : ℝ) * θ = 3 * (2 * θ) by ring, Real.cos_three_mul]
    have h2 : Real.cos ((2 : ℕ) * θ) = Real.cos (2 * θ) := by norm_num
    rw [h2, h4, h6]
    ring
  rw [hrewrite]
  have hc0 : IntervalIntegrable (fun _ : ℝ => (1 + ε ^ 2 / 4 : ℝ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun θ : ℝ => (ε + (15 / 8 : ℝ) * ε ^ 3) * Real.cos ((2 : ℕ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hc4 : IntervalIntegrable (fun θ : ℝ => -(ε ^ 2 / 4) * Real.cos ((4 : ℕ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hc6 : IntervalIntegrable (fun θ : ℝ => -((15 / 8 : ℝ) * ε ^ 3) * Real.cos ((6 : ℕ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hc0.add hc2).add hc4) hc6,
      intervalIntegral.integral_add (hc0.add hc2) hc4,
      intervalIntegral.integral_add hc0 hc2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cos_nat_mul 2 (by omega), integral_cos_nat_mul 4 (by omega),
      integral_cos_nat_mul 6 (by omega)]
  ring

/-- Exact polynomial factorization identity for the 4th-order ellipse arc-length residual. -/
private lemma ellipse_poly_residual_id (ε c : ℝ) :
    (1 - ε ^ 2) ^ 2 * (1 + 6 * ε ^ 2 + ε ^ 4 - 4 * ε * (1 + ε ^ 2) * c) -
      (1 + ε * c + ε ^ 2 * ((1 - c ^ 2) / 2) + ε ^ 3 * ((15 / 2 : ℝ) * (c - c ^ 3))) ^ 2 *
        (1 + ε ^ 2 - 2 * ε * c) ^ 3 =
    ε ^ 4 * (
      (-10 + 4 * c * ε + 4 * ε ^ 2 - 4 * c * ε ^ 3 + ε ^ 4) -
      ((3 + 12 * c ^ 2 - 24 * c ^ 2 - 16 * c ^ 4 - 96 * c * (c - c ^ 3)) +
        ((-12 * c - 8 * c ^ 3) + 16 * (c - c ^ 3) * (3 + 12 * c ^ 2)) * ε +
        (16 * (c - c ^ 3) * (-12 * c - 8 * c ^ 3)) * ε ^ 2) -
      ((((1 - c ^ 2) / 2) ^ 2 + 2 * c * ((15 / 2 : ℝ) * (c - c ^ 3)) +
        2 * ((1 - c ^ 2) / 2) * ((15 / 2 : ℝ) * (c - c ^ 3)) * ε +
        ((15 / 2 : ℝ) * (c - c ^ 3)) ^ 2 * ε ^ 2) * (1 + ε ^ 2 - 2 * ε * c) ^ 3) -
      ((1 + 2 * c * ε + ε ^ 2 + 16 * (c - c ^ 3) * ε ^ 3) * ((3 + 12 * c ^ 2) - 6 * c * ε + ε ^ 2))) := by
  ring

/-- Algebraic polynomial residual bound for `|A(ε, c) - P(ε, c)² Q(ε, c)³| ≤ 1100 ε⁴`. -/
private lemma ellipse_poly_residual_bound {ε c : ℝ}
    (hε0 : 0 < ε) (hε : ε < (1 / 4 : ℝ)) (hc_abs : |c| ≤ 1) :
    |(1 - ε ^ 2) ^ 2 * (1 + 6 * ε ^ 2 + ε ^ 4 - 4 * ε * (1 + ε ^ 2) * c) -
      (1 + ε * c + ε ^ 2 * ((1 - c ^ 2) / 2) + ε ^ 3 * ((15 / 2 : ℝ) * (c - c ^ 3))) ^ 2 *
        (1 + ε ^ 2 - 2 * ε * c) ^ 3| ≤ 1100 * ε ^ 4 := by
  have hc_lo : -1 ≤ c := (abs_le.mp hc_abs).1
  have hc_hi : c ≤ 1 := (abs_le.mp hc_abs).2
  have hc2_le : c ^ 2 ≤ 1 := by nlinarith
  have hc3_abs : |c ^ 3| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg c) hc_abs
  have hc4_le : c ^ 4 ≤ 1 := by
    have : (c ^ 2) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (sq_nonneg c) hc2_le 2
    linarith
  have hcc_abs : |c - c ^ 3| ≤ 2 := by
    calc |c - c ^ 3| ≤ |c| + |c ^ 3| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hc_abs hc3_abs
      _ = 2 := by norm_num
  have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith
  have hε3 : ε ^ 3 ≤ 1 / 64 := pow_le_pow_left₀ (le_of_lt hε0) (le_of_lt hε) 3 |> le_trans <| by norm_num
  have hε4 : ε ^ 4 ≤ 1 / 256 := pow_le_pow_left₀ (le_of_lt hε0) (le_of_lt hε) 4 |> le_trans <| by norm_num
  rw [ellipse_poly_residual_id ε c, abs_mul, abs_of_pos (pow_pos hε0 4)]
  -- Bound each of the 4 residual pieces separately.
  have hW_abs : |-10 + 4 * c * ε + 4 * ε ^ 2 - 4 * c * ε ^ 3 + ε ^ 4| ≤ 20 := by
    have h1 : |4 * c * ε| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hε0]
      nlinarith [abs_nonneg c]
    have h2 : |4 * c * ε ^ 3| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (pow_pos hε0 3)]
      calc 4 * |c| * ε ^ 3 ≤ 4 * 1 * (1 / 64) := by
            have := mul_le_mul hc_abs hε3 (pow_nonneg (le_of_lt hε0) 3) (by norm_num)
            linarith
        _ ≤ 1 := by norm_num
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]; constructor <;> linarith [sq_nonneg ε, pow_nonneg (le_of_lt hε0) 4]
  have hT_abs :
      |(3 + 12 * c ^ 2 - 24 * c ^ 2 - 16 * c ^ 4 - 96 * c * (c - c ^ 3)) +
        ((-12 * c - 8 * c ^ 3) + 16 * (c - c ^ 3) * (3 + 12 * c ^ 2)) * ε +
        (16 * (c - c ^ 3) * (-12 * c - 8 * c ^ 3)) * ε ^ 2| ≤ 500 := by
    have hT0 : |3 + 12 * c ^ 2 - 24 * c ^ 2 - 16 * c ^ 4 - 96 * c * (c - c ^ 3)| ≤ 250 := by
      have hcc_c : |96 * c * (c - c ^ 3)| ≤ 192 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 96)]
        have := mul_le_mul hc_abs hcc_abs (abs_nonneg _) (by norm_num)
        linarith
      have hcc_c' := abs_le.mp hcc_c
      rw [abs_le]; constructor <;> linarith [sq_nonneg c, pow_nonneg (sq_nonneg c) 2]
    have hT1 : |(-12 * c - 8 * c ^ 3) + 16 * (c - c ^ 3) * (3 + 12 * c ^ 2)| ≤ 500 := by
      have hc3' := abs_le.mp hc3_abs
      have hp1 : |16 * (c - c ^ 3) * (3 + 12 * c ^ 2)| ≤ 480 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16),
            abs_of_pos (by nlinarith : 0 < 3 + 12 * c ^ 2)]
        have h312 : 3 + 12 * c ^ 2 ≤ 15 := by linarith
        have := mul_le_mul hcc_abs h312 (by nlinarith) (by norm_num)
        linarith
      have hp1' := abs_le.mp hp1
      rw [abs_le]; constructor <;> linarith
    have hT2 : |16 * (c - c ^ 3) * (-12 * c - 8 * c ^ 3)| ≤ 640 := by
      have hc3' := abs_le.mp hc3_abs
      have hlin : |-12 * c - 8 * c ^ 3| ≤ 20 := by rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have := mul_le_mul hcc_abs hlin (abs_nonneg _) (by norm_num)
      linarith
    have hT0' := abs_le.mp hT0
    have hT1e : |((-12 * c - 8 * c ^ 3) + 16 * (c - c ^ 3) * (3 + 12 * c ^ 2)) * ε| ≤ 125 := by
      rw [abs_mul, abs_of_pos hε0]
      have := mul_le_mul hT1 (le_of_lt hε) (le_of_lt hε0) (by norm_num)
      linarith
    have hT2e : |(16 * (c - c ^ 3) * (-12 * c - 8 * c ^ 3)) * ε ^ 2| ≤ 40 := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hε0)]
      have := mul_le_mul hT2 hε2 (sq_nonneg ε) (by norm_num)
      linarith
    have hT1e' := abs_le.mp hT1e
    have hT2e' := abs_le.mp hT2e
    rw [abs_le]; constructor <;> linarith
  have hp2_abs : |(1 - c ^ 2) / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg c]
  have hp3_abs : |(15 / 2 : ℝ) * (c - c ^ 3)| ≤ 15 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 2)]; linarith
  have hU_abs :
      |((1 - c ^ 2) / 2) ^ 2 + 2 * c * ((15 / 2 : ℝ) * (c - c ^ 3)) +
        2 * ((1 - c ^ 2) / 2) * ((15 / 2 : ℝ) * (c - c ^ 3)) * ε +
        ((15 / 2 : ℝ) * (c - c ^ 3)) ^ 2 * ε ^ 2| ≤ 55 := by
    have h1 : ((1 - c ^ 2) / 2) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hp2_abs 2; rw [sq_abs] at this; linarith
    have h2 : |2 * c * ((15 / 2 : ℝ) * (c - c ^ 3))| ≤ 30 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := mul_le_mul hc_abs hp3_abs (abs_nonneg _) (by norm_num); linarith
    have h3 : |2 * ((1 - c ^ 2) / 2) * ((15 / 2 : ℝ) * (c - c ^ 3)) * ε| ≤ 8 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε0]
      have ha := mul_le_mul hp2_abs hp3_abs (abs_nonneg _) (by norm_num)
      have hb := mul_le_mul ha (le_of_lt hε) (le_of_lt hε0) (by norm_num)
      linarith
    have h4 : ((15 / 2 : ℝ) * (c - c ^ 3)) ^ 2 * ε ^ 2 ≤ 15 := by
      have hp3sq : ((15 / 2 : ℝ) * (c - c ^ 3)) ^ 2 ≤ 225 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hp3_abs 2; rw [sq_abs] at this; linarith
      have := mul_le_mul hp3sq hε2 (sq_nonneg ε) (by norm_num); linarith
    have h2' := abs_le.mp h2
    have h3' := abs_le.mp h3
    rw [abs_le]; constructor <;>
      linarith [sq_nonneg ((1 - c ^ 2) / 2),
        mul_nonneg (sq_nonneg ((15 / 2 : ℝ) * (c - c ^ 3))) (sq_nonneg ε)]
  have hQ_nn : 0 ≤ 1 + ε ^ 2 - 2 * ε * c := by nlinarith
  have hQ_le : 1 + ε ^ 2 - 2 * ε * c ≤ 2 := by nlinarith
  have hQ3_le : (1 + ε ^ 2 - 2 * ε * c) ^ 3 ≤ 8 := by
    calc (1 + ε ^ 2 - 2 * ε * c) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hQ_nn hQ_le 3
      _ = 8 := by norm_num
  have hUQ_abs :
      |(((1 - c ^ 2) / 2) ^ 2 + 2 * c * ((15 / 2 : ℝ) * (c - c ^ 3)) +
        2 * ((1 - c ^ 2) / 2) * ((15 / 2 : ℝ) * (c - c ^ 3)) * ε +
        ((15 / 2 : ℝ) * (c - c ^ 3)) ^ 2 * ε ^ 2) * (1 + ε ^ 2 - 2 * ε * c) ^ 3| ≤ 440 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hQ_nn 3)]
    have := mul_le_mul hU_abs hQ3_le (pow_nonneg hQ_nn 3) (by norm_num); linarith
  have hV_abs : |(3 + 12 * c ^ 2) - 6 * c * ε + ε ^ 2| ≤ 20 := by
    have h6c : |6 * c * ε| ≤ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hε0]
      have := mul_le_mul hc_abs (le_of_lt hε) (le_of_lt hε0) (by norm_num); linarith
    have h6c' := abs_le.mp h6c
    rw [abs_le]; constructor <;> linarith [sq_nonneg c, sq_nonneg ε]
  have hP2low_abs : |1 + 2 * c * ε + ε ^ 2 + 16 * (c - c ^ 3) * ε ^ 3| ≤ 3 := by
    have h2c : |2 * c * ε| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε0]
      have := mul_le_mul hc_abs (le_of_lt hε) (le_of_lt hε0) (by norm_num); linarith
    have h16 : |16 * (c - c ^ 3) * ε ^ 3| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos (pow_pos hε0 3)]
      have := mul_le_mul hcc_abs hε3 (pow_nonneg (le_of_lt hε0) 3) (by norm_num); linarith
    have h2c' := abs_le.mp h2c
    have h16' := abs_le.mp h16
    rw [abs_le]; constructor <;> linarith [sq_nonneg ε]
  have hPV_abs :
      |(1 + 2 * c * ε + ε ^ 2 + 16 * (c - c ^ 3) * ε ^ 3) *
        ((3 + 12 * c ^ 2) - 6 * c * ε + ε ^ 2)| ≤ 60 := by
    rw [abs_mul]
    have := mul_le_mul hP2low_abs hV_abs (abs_nonneg _) (by norm_num); linarith
  have hbig :
      |(-10 + 4 * c * ε + 4 * ε ^ 2 - 4 * c * ε ^ 3 + ε ^ 4) -
        ((3 + 12 * c ^ 2 - 24 * c ^ 2 - 16 * c ^ 4 - 96 * c * (c - c ^ 3)) +
          ((-12 * c - 8 * c ^ 3) + 16 * (c - c ^ 3) * (3 + 12 * c ^ 2)) * ε +
          (16 * (c - c ^ 3) * (-12 * c - 8 * c ^ 3)) * ε ^ 2) -
        ((((1 - c ^ 2) / 2) ^ 2 + 2 * c * ((15 / 2 : ℝ) * (c - c ^ 3)) +
          2 * ((1 - c ^ 2) / 2) * ((15 / 2 : ℝ) * (c - c ^ 3)) * ε +
          ((15 / 2 : ℝ) * (c - c ^ 3)) ^ 2 * ε ^ 2) * (1 + ε ^ 2 - 2 * ε * c) ^ 3) -
        ((1 + 2 * c * ε + ε ^ 2 + 16 * (c - c ^ 3) * ε ^ 3) *
          ((3 + 12 * c ^ 2) - 6 * c * ε + ε ^ 2))| ≤ 1100 := by
    have hW' := abs_le.mp hW_abs
    have hT' := abs_le.mp hT_abs
    have hUQ' := abs_le.mp hUQ_abs
    have hPV' := abs_le.mp hPV_abs
    rw [abs_le]; constructor <;> linarith
  have := mul_le_mul_of_nonneg_left hbig (pow_nonneg (le_of_lt hε0) 4)
  linarith

/-- Pointwise `O(ε⁴)` approximation of the arc-length integrand `√(r_ε² + (r_ε')²)` for `ε ∈ (0, 1/4)`. -/
private lemma ellipse_integrand_approx {ε : ℝ} (hε0 : 0 < ε) (hε : ε < (1 / 4 : ℝ)) (θ : ℝ) :
    |Real.sqrt ((ellipseRadius ε θ) ^ 2 + (deriv (ellipseRadius ε) θ) ^ 2) -
      ellipsePerimApprox ε θ| ≤ 14000 * ε ^ 4 := by
  have hε1 : ε < 1 := by linarith
  set c : ℝ := Real.cos (2 * θ)
  have hc_abs : |c| ≤ 1 := Real.abs_cos_le_one (2 * θ)
  have hc2_le : c ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg c) hc_abs 2
    rw [sq_abs] at this; linarith
  set S : ℝ := Real.sqrt ((ellipseRadius ε θ) ^ 2 + (deriv (ellipseRadius ε) θ) ^ 2)
  set P : ℝ := ellipsePerimApprox ε θ
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hP_ge : (1 / 2 : ℝ) ≤ P := by
    have h1 : |ε * c| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hε0]; nlinarith
    have h2 : 0 ≤ ε ^ 2 * ((1 - c ^ 2) / 2) := by nlinarith [sq_nonneg ε]
    have hcc : |c - c ^ 3| ≤ 2 := by
      have hc3 : |c ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg c) hc_abs
      calc |c - c ^ 3| ≤ |c| + |c ^ 3| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hc_abs hc3
        _ = 2 := by norm_num
    have hε3 : ε ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hε0) (le_of_lt hε) 3
    have h3 : |ε ^ 3 * ((15 / 2 : ℝ) * (c - c ^ 3))| ≤ 15 / 64 := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hε0 3), abs_of_pos (by norm_num : (0 : ℝ) < 15 / 2)]
      nlinarith [abs_nonneg (c - c ^ 3), pow_pos hε0 3]
    have h1' := (abs_le.mp h1).1
    have h3' := (abs_le.mp h3).1
    change (1 / 2 : ℝ) ≤ 1 + ε * c + ε ^ 2 * ((1 - c ^ 2) / 2) + ε ^ 3 * ((15 / 2 : ℝ) * (c - c ^ 3))
    linarith
  have hSP_pos : (1 / 2 : ℝ) ≤ S + P := by linarith
  have hS_sq : S ^ 2 = (ellipseRadius ε θ) ^ 2 + (deriv (ellipseRadius ε) θ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hdiff : |S - P| ≤ 2 * |S ^ 2 - P ^ 2| := by
    have hmul : (S - P) * (S + P) = S ^ 2 - P ^ 2 := by ring
    have habs : |S - P| * (S + P) = |S ^ 2 - P ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < S + P), ← abs_mul, hmul]
    nlinarith [abs_nonneg (S - P)]
  rw [hS_sq, ellipse_ds_sq hε0 hε1 θ] at hdiff
  set Q : ℝ := ellipseQ ε θ
  have hQ_ge : (9 / 16 : ℝ) ≤ Q := by
    have h1 : (1 - ε) ^ 2 ≤ Q := ellipseQ_ge_sq (le_of_lt hε0) θ
    nlinarith
  have hQ_pos : 0 < Q := by linarith
  have hQ3_ge : (729 / 4096 : ℝ) ≤ Q ^ 3 := by
    calc (729 / 4096 : ℝ) = (9 / 16 : ℝ) ^ 3 := by norm_num
      _ ≤ Q ^ 3 := pow_le_pow_left₀ (by norm_num) hQ_ge 3
  have hfrac :
      (1 - ε ^ 2) ^ 2 * (1 + 6 * ε ^ 2 + ε ^ 4 - 4 * ε * (1 + ε ^ 2) * c) / Q ^ 3 - P ^ 2 =
      ((1 - ε ^ 2) ^ 2 * (1 + 6 * ε ^ 2 + ε ^ 4 - 4 * ε * (1 + ε ^ 2) * c) - P ^ 2 * Q ^ 3) / Q ^ 3 := by
    field_simp [ne_of_gt hQ_pos]
  have hres := ellipse_poly_residual_bound hε0 hε hc_abs
  have hfrac_bound :
      |(1 - ε ^ 2) ^ 2 * (1 + 6 * ε ^ 2 + ε ^ 4 - 4 * ε * (1 + ε ^ 2) * c) / Q ^ 3 - P ^ 2| ≤
        7000 * ε ^ 4 := by
    rw [hfrac, abs_div, abs_of_pos (pow_pos hQ_pos 3), div_le_iff₀ (pow_pos hQ_pos 3)]
    calc |(1 - ε ^ 2) ^ 2 * (1 + 6 * ε ^ 2 + ε ^ 4 - 4 * ε * (1 + ε ^ 2) * c) - P ^ 2 * Q ^ 3|
        ≤ 1100 * ε ^ 4 := hres
      _ ≤ 7000 * ε ^ 4 * (729 / 4096) := by nlinarith [pow_nonneg (le_of_lt hε0) 4]
      _ ≤ 7000 * ε ^ 4 * Q ^ 3 := mul_le_mul_of_nonneg_left hQ3_ge (by positivity)
  calc |S - P| ≤ 2 * |(1 - ε ^ 2) ^ 2 * (1 + 6 * ε ^ 2 + ε ^ 4 - 4 * ε * (1 + ε ^ 2) * c) / Q ^ 3 - P ^ 2| := hdiff
    _ ≤ 2 * (7000 * ε ^ 4) := by linarith
    _ = 14000 * ε ^ 4 := by ring

/-- `C02`: Theorem 1.1(1) ellipse geometry, fourth-order perimeter/flux asymptotics,
and exact overhang constants. -/
theorem thm_1_1_ellipse_core_proved :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      polarArea (ellipseRadius ε) = Real.pi * (1 - ε ^ 2) ∧
      polarArea (ellipseRadius ε) < Real.pi) ∧
    (∃ ε₀ > 0, ∃ C > 0, ε₀ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      |polarPerim (ellipseRadius ε) - 2 * Real.pi * (1 + ε ^ 2 / 4)| ≤ C * ε ^ 4 ∧
      |(polarPerim (ellipseRadius ε) - 2 * polarArea (ellipseRadius ε)) -
          (5 / 2 : ℝ) * Real.pi * ε ^ 2| ≤ C * ε ^ 4) ∧
    deltaCrit (fun θ => Real.cos (2 * θ)) = (15 : ℝ) / 8 ∧
    Real.sqrt ((11 : ℝ) / 8) - (3 / 2 : ℝ) < 0 := by
  refine ⟨?_, ?_, deltaCrit_cos_two, ?_⟩
  · intro ε hε0 hε1
    have harea := polarArea_ellipse hε0 hε1
    refine ⟨harea, ?_⟩
    rw [harea]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [sq_pos_of_pos hε0]
  · refine ⟨1 / 4, by norm_num, 28000 * Real.pi, by positivity, by norm_num, ?_⟩
    intro ε hε0 hε
    have hε1 : ε < 1 := by linarith
    have hcont_S : Continuous (fun θ =>
        Real.sqrt ((ellipseRadius ε θ) ^ 2 + (deriv (ellipseRadius ε) θ) ^ 2)) := by
      have heq : (fun θ => Real.sqrt ((ellipseRadius ε θ) ^ 2 + (deriv (ellipseRadius ε) θ) ^ 2)) =
          fun θ => Real.sqrt ((1 - ε ^ 2) ^ 2 *
            (1 + 6 * ε ^ 2 + ε ^ 4 - 4 * ε * (1 + ε ^ 2) * Real.cos (2 * θ)) /
            (ellipseQ ε θ) ^ 3) := by
        funext θ; rw [ellipse_ds_sq hε0 hε1 θ]
      rw [heq]
      refine Real.continuous_sqrt.comp (Continuous.div ?_ ?_ ?_)
      · exact continuous_const.mul (continuous_const.sub (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
      · exact (continuous_const.sub (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).pow 3
      · intro θ
        have hQ : 0 < ellipseQ ε θ :=
          lt_of_lt_of_le (by nlinarith) (ellipseQ_ge_sq (le_of_lt hε0) θ)
        exact ne_of_gt (pow_pos hQ 3)
    have hcont_P : Continuous (ellipsePerimApprox ε) := by
      unfold ellipsePerimApprox
      have hc : Continuous (fun θ : ℝ => Real.cos (2 * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      exact ((continuous_const.add (continuous_const.mul hc)).add
        (continuous_const.mul ((continuous_const.sub (hc.pow 2)).div_const 2))).add
        (continuous_const.mul (continuous_const.mul (hc.sub (hc.pow 3))))
    have hperim : |polarPerim (ellipseRadius ε) - 2 * Real.pi * (1 + ε ^ 2 / 4)| ≤
        (28000 * Real.pi) * ε ^ 4 := by
      unfold polarPerim
      rw [← integral_ellipsePerimApprox ε,
          ← intervalIntegral.integral_sub (hcont_S.intervalIntegrable _ _)
            (hcont_P.intervalIntegrable _ _)]
      have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      calc |∫ θ in (0 : ℝ)..(2 * Real.pi),
              (Real.sqrt ((ellipseRadius ε θ) ^ 2 + (deriv (ellipseRadius ε) θ) ^ 2) -
                ellipsePerimApprox ε θ)|
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
              |Real.sqrt ((ellipseRadius ε θ) ^ 2 + (deriv (ellipseRadius ε) θ) ^ 2) -
                ellipsePerimApprox ε θ| :=
            intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), (14000 * ε ^ 4 : ℝ) := by
            refine intervalIntegral.integral_mono_on hle
              ((hcont_S.sub hcont_P).abs.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun θ _ => ?_
            exact ellipse_integrand_approx hε0 hε θ
        _ = (28000 * Real.pi) * ε ^ 4 := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    refine ⟨hperim, ?_⟩
    rw [polarArea_ellipse hε0 hε1]
    have hEq : (polarPerim (ellipseRadius ε) - 2 * (Real.pi * (1 - ε ^ 2))) -
        (5 / 2 : ℝ) * Real.pi * ε ^ 2 =
        polarPerim (ellipseRadius ε) - 2 * Real.pi * (1 + ε ^ 2 / 4) := by ring
    rw [hEq]
    exact hperim
  · have hlt : Real.sqrt ((11 : ℝ) / 8) < (3 / 2 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

end LopezCMC.Proofs
