module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.Thresholds
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Track B: Golden-Ratio Lower Convex Envelope (Theorem 1.3, Steps 2--3)

Proves `thm_1_3_golden_envelope` (C12): golden ratio `u_* = (√5 - 1)/2`,
exact `C¹` lower convex envelope `φ** ≤ φ` on `(0, 1]`, and strict monotonicity
of `p ↦ p φ**(2a/p)` on `(2a, ∞)`.
-/

namespace LopezCMC.Proofs

open LopezCMC

lemma uStar_sq_add : uStar ^ 2 + uStar = 1 := by
  unfold uStar
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma uStar_pos : 0 < uStar := by
  unfold uStar
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma uStar_lt_one : uStar < 1 := by
  unfold uStar
  have h5 : Real.sqrt 5 < 3 := by
    have : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h9 : Real.sqrt 9 = 3 := by
      have : (9 : ℝ) = 3 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    linarith
  linarith

lemma uStar_lt_sqrt_two_thirds : uStar < Real.sqrt ((2 : ℝ) / 3) := by
  have hsq : uStar ^ 2 < (2 : ℝ) / 3 := by
    unfold uStar
    have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5gt : (5 : ℝ) / 3 < Real.sqrt 5 := by
      have h1 : ((5 : ℝ) / 3) ^ 2 < 5 := by norm_num
      have h2 : Real.sqrt (((5 : ℝ) / 3) ^ 2) < Real.sqrt 5 :=
        Real.sqrt_lt_sqrt (by positivity) h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    nlinarith
  have := Real.sqrt_lt_sqrt (sq_nonneg uStar) hsq
  rwa [Real.sqrt_sq uStar_pos.le] at this

lemma one_sub_uStar_sq : 1 - uStar ^ 2 = uStar := by
  linarith [uStar_sq_add]

lemma one_sub_uStar : 1 - uStar = uStar ^ 2 := by
  linarith [uStar_sq_add]

lemma uStar_rpow_five_halves :
    uStar ^ ((5 : ℝ) / 2) = uStar ^ 2 * Real.sqrt uStar := by
  have hpos : 0 < uStar := uStar_pos
  have hsplit : ((5 : ℝ) / 2) = (2 : ℝ) + (1 / 2 : ℝ) := by norm_num
  rw [hsplit, Real.rpow_add hpos, Real.rpow_two, ← Real.sqrt_eq_rpow]

lemma uStar_rpow_neg_five_halves :
    uStar ^ (-(5 : ℝ) / 2) = (uStar ^ 2 * Real.sqrt uStar)⁻¹ := by
  have hneg : (-(5 : ℝ) / 2) = -((5 : ℝ) / 2) := by ring
  rw [hneg, Real.rpow_neg uStar_pos.le, uStar_rpow_five_halves]

lemma phiEnv_match_at_uStar :
    uStar ^ (-(5 : ℝ) / 2) * (1 - uStar) = phiCoarea uStar := by
  rw [uStar_rpow_neg_five_halves, one_sub_uStar]
  unfold phiCoarea
  rw [one_sub_uStar_sq]
  have hu : uStar ≠ 0 := uStar_pos.ne'
  have hsq : Real.sqrt uStar ≠ 0 := (Real.sqrt_pos.mpr uStar_pos).ne'
  have hsq2 : Real.sqrt uStar ^ 2 = uStar := Real.sq_sqrt uStar_pos.le
  field_simp [hu, hsq]
  linarith [hsq2]

lemma hasDerivAt_phiCoarea {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt phiCoarea (-(1 / (u ^ 2 * Real.sqrt (1 - u ^ 2)))) u := by
  unfold phiCoarea
  have h1u : 0 < 1 - u ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u
  have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * u ^ (2 - 1)) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((0 - 2 * u ^ (2 - 1)) / (2 * Real.sqrt (1 - u ^ 2))) u :=
    hsub.sqrt h1u.ne'
  have hdiv : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2) / t)
      (((0 - 2 * u ^ (2 - 1)) / (2 * Real.sqrt (1 - u ^ 2)) * u - Real.sqrt (1 - u ^ 2) * 1) / u ^ 2) u :=
    hsqrt.div (hasDerivAt_id' u) hu0.ne'
  refine hdiv.congr_deriv ?_
  set s := Real.sqrt (1 - u ^ 2)
  have hsq2 : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
  field_simp [hu0.ne', hsq_pos.ne']
  norm_num
  nlinarith [hsq2]

/-- Derivative of the lower convex envelope `φ**` on `(0, 1)`. -/
noncomputable def phiEnvDeriv (u : ℝ) : ℝ :=
  if u ≤ uStar then -(1 / (u ^ 2 * Real.sqrt (1 - u ^ 2))) else -(uStar ^ (-(5 : ℝ) / 2))

lemma phiEnvDeriv_match_at_uStar :
    -(1 / (uStar ^ 2 * Real.sqrt (1 - uStar ^ 2))) = -(uStar ^ (-(5 : ℝ) / 2)) := by
  rw [one_sub_uStar_sq, uStar_rpow_neg_five_halves, one_div]

lemma hasDerivAt_phiEnv {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt phiEnv (phiEnvDeriv u) u := by
  rcases lt_trichotomy u uStar with hlt | rfl | hgt
  · have heq : phiEnv =ᶠ[nhds u] phiCoarea := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      simp [phiEnv, le_of_lt ht]
    have hd := (hasDerivAt_phiCoarea hu0 hu1).congr_of_eventuallyEq heq
    simpa [phiEnvDeriv, le_of_lt hlt] using hd
  · have hleft : HasDerivWithinAt phiEnv (-(uStar ^ (-(5 : ℝ) / 2))) (Set.Iic uStar) uStar := by
      have hd := (hasDerivAt_phiCoarea hu0 hu1).hasDerivWithinAt (s := Set.Iic uStar)
      rw [phiEnvDeriv_match_at_uStar] at hd
      refine hd.congr (fun t ht => ?_) ?_
      · simp [phiEnv, Set.mem_Iic.mp ht]
      · simp [phiEnv]
    have hright : HasDerivWithinAt phiEnv (-(uStar ^ (-(5 : ℝ) / 2))) (Set.Ici uStar) uStar := by
      have hlin : HasDerivAt (fun t : ℝ => uStar ^ (-(5 : ℝ) / 2) * (1 - t))
          (-(uStar ^ (-(5 : ℝ) / 2))) uStar := by
        have hsub : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (0 - 1) uStar :=
          (hasDerivAt_const uStar (1 : ℝ)).sub (hasDerivAt_id' uStar)
        refine (hsub.const_mul (uStar ^ (-(5 : ℝ) / 2))).congr_deriv ?_
        ring
      refine (hlin.hasDerivWithinAt (s := Set.Ici uStar)).congr (fun t ht => ?_) ?_
      · rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt'
        · simp [phiEnv, phiEnv_match_at_uStar]
        · simp [phiEnv, not_le.mpr hlt']
      · simp [phiEnv, phiEnv_match_at_uStar]
    have hunion : HasDerivWithinAt phiEnv (-(uStar ^ (-(5 : ℝ) / 2)))
        (Set.Iic uStar ∪ Set.Ici uStar) uStar := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    refine hunion.congr_deriv ?_
    simp only [phiEnvDeriv, le_rfl, ↓reduceIte]
    exact phiEnvDeriv_match_at_uStar.symm
  · have heq : phiEnv =ᶠ[nhds u] (fun t => uStar ^ (-(5 : ℝ) / 2) * (1 - t)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      simp [phiEnv, not_le.mpr ht]
    have hlin : HasDerivAt (fun t : ℝ => uStar ^ (-(5 : ℝ) / 2) * (1 - t))
        (-(uStar ^ (-(5 : ℝ) / 2))) u := by
      have hsub : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (0 - 1) u :=
        (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)
      refine (hsub.const_mul (uStar ^ (-(5 : ℝ) / 2))).congr_deriv ?_
      ring
    have hd := hlin.congr_of_eventuallyEq heq
    simpa [phiEnvDeriv, not_le.mpr hgt] using hd

lemma continuousOn_phiEnvDeriv : ContinuousOn phiEnvDeriv (Set.Ioo 0 1) := by
  intro u hu
  rcases lt_trichotomy u uStar with hlt | rfl | hgt
  · have h_eq : phiEnvDeriv =ᶠ[nhds u] (fun t => -(1 / (t ^ 2 * Real.sqrt (1 - t ^ 2)))) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      simp [phiEnvDeriv, le_of_lt ht]
    have hc : ContinuousAt (fun t : ℝ => -(1 / (t ^ 2 * Real.sqrt (1 - t ^ 2)))) u := by
      have hu0 : 0 < u := hu.1
      have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hden : u ^ 2 * Real.sqrt (1 - u ^ 2) ≠ 0 := by positivity
      fun_prop (disch := exact hden)
    exact (hc.congr h_eq.symm).continuousWithinAt
  · have hc_left : ContinuousWithinAt phiEnvDeriv (Set.Iic uStar) uStar := by
      have hu0 : 0 < uStar := uStar_pos
      have h1u : 0 < 1 - uStar ^ 2 := by linarith [one_sub_uStar_sq, uStar_pos]
      have hden : uStar ^ 2 * Real.sqrt (1 - uStar ^ 2) ≠ 0 := by positivity
      have hc : ContinuousAt (fun t : ℝ => -(1 / (t ^ 2 * Real.sqrt (1 - t ^ 2)))) uStar := by
        fun_prop (disch := exact hden)
      refine hc.continuousWithinAt.congr (fun t ht => ?_) ?_
      · simp [phiEnvDeriv, Set.mem_Iic.mp ht]
      · simp [phiEnvDeriv]
    have hc_right : ContinuousWithinAt phiEnvDeriv (Set.Ici uStar) uStar := by
      have hc : ContinuousAt (fun _ : ℝ => -(uStar ^ (-(5 : ℝ) / 2))) uStar := continuousAt_const
      refine hc.continuousWithinAt.congr (fun t ht => ?_) ?_
      · rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt'
        · simp only [phiEnvDeriv, le_rfl, ↓reduceIte]
          exact phiEnvDeriv_match_at_uStar
        · simp [phiEnvDeriv, not_le.mpr hlt']
      · simp only [phiEnvDeriv, le_rfl, ↓reduceIte]
        exact phiEnvDeriv_match_at_uStar
    have hunion := hc_left.union hc_right
    rw [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
    exact hunion.continuousWithinAt
  · have h_eq : phiEnvDeriv =ᶠ[nhds u] (fun _ => -(uStar ^ (-(5 : ℝ) / 2))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      simp [phiEnvDeriv, not_le.mpr ht]
    exact (continuousAt_const.congr h_eq.symm).continuousWithinAt

lemma contDiffOn_one_phiEnv : ContDiffOn ℝ 1 phiEnv (Set.Ioo 0 1) := by
  refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := 0)).mpr ⟨?_, ?_, ?_⟩
  · exact fun u hu => (hasDerivAt_phiEnv hu.1 hu.2).differentiableAt.differentiableWithinAt
  · simp
  · rw [contDiffOn_zero]
    refine continuousOn_phiEnvDeriv.congr (fun u hu => ?_)
    exact (hasDerivAt_phiEnv hu.1 hu.2).deriv

lemma continuousOn_phiEnv_Ioc : ContinuousOn phiEnv (Set.Ioc 0 1) := by
  intro u hu
  by_cases hlt : u < 1
  · exact (hasDerivAt_phiEnv hu.1 hlt).continuousAt.continuousWithinAt
  · have hu1 : u = 1 := le_antisymm hu.2 (not_lt.mp hlt)
    subst hu1
    have h_eq : phiEnv =ᶠ[nhds (1 : ℝ)] (fun t => uStar ^ (-(5 : ℝ) / 2) * (1 - t)) := by
      filter_upwards [isOpen_Ioi.mem_nhds uStar_lt_one] with t ht
      simp [phiEnv, not_le.mpr ht]
    have hc : ContinuousAt (fun t : ℝ => uStar ^ (-(5 : ℝ) / 2) * (1 - t)) 1 := by fun_prop
    exact (hc.congr h_eq.symm).continuousWithinAt

private lemma monotoneOn_u_sq_sqrt :
    MonotoneOn (fun u : ℝ => u ^ 2 * Real.sqrt (1 - u ^ 2)) (Set.Ioc 0 uStar) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := hy.1
  have hx_lt : x < Real.sqrt ((2 : ℝ) / 3) := lt_of_le_of_lt hx.2 uStar_lt_sqrt_two_thirds
  have hy_lt : y < Real.sqrt ((2 : ℝ) / 3) := lt_of_le_of_lt hy.2 uStar_lt_sqrt_two_thirds
  have hx_sq : x ^ 2 < (2 : ℝ) / 3 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
    nlinarith [hx0]
  have hy_sq : y ^ 2 < (2 : ℝ) / 3 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
    nlinarith [hy0]
  have h1x : 0 ≤ 1 - x ^ 2 := by linarith
  have h1y : 0 ≤ 1 - y ^ 2 := by linarith
  have hpoly : x ^ 4 * (1 - x ^ 2) ≤ y ^ 4 * (1 - y ^ 2) := by
    set a := x ^ 2
    set b := y ^ 2
    have hab : a ≤ b := by nlinarith
    have ha0 : 0 ≤ a := sq_nonneg x
    have hb0 : 0 ≤ b := sq_nonneg y
    -- b^2(1-b) - a^2(1-a) = (b - a) * (b + a - (b^2 + a*b + a^2))
    have hfac : b ^ 2 * (1 - b) - a ^ 2 * (1 - a) =
        (b - a) * (a * (1 - a - b) + b * (1 - b) - 0) := by ring
    have hpos_factor : 0 ≤ b + a - (b ^ 2 + a * b + a ^ 2) := by
      have : b + a - (b ^ 2 + a * b + a ^ 2) =
          (a * (2 / 3 - a) + b * (2 / 3 - b)) + (a * (1 / 3 - b / 2) + b * (1 / 3 - a / 2)) := by
        ring
      nlinarith
    have hdiff : b ^ 2 * (1 - b) - a ^ 2 * (1 - a) = (b - a) * (b + a - (b ^ 2 + a * b + a ^ 2)) := by
      ring
    nlinarith
  have hsq_le : (x ^ 2 * Real.sqrt (1 - x ^ 2)) ^ 2 ≤ (y ^ 2 * Real.sqrt (1 - y ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h1x, Real.sq_sqrt h1y]
    ring_nf at hpoly ⊢
    exact hpoly
  have hx_nn : 0 ≤ x ^ 2 * Real.sqrt (1 - x ^ 2) := by positivity
  have hy_nn : 0 ≤ y ^ 2 * Real.sqrt (1 - y ^ 2) := by positivity
  nlinarith

lemma monotoneOn_phiEnvDeriv : MonotoneOn phiEnvDeriv (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  by_cases hxu : x ≤ uStar
  · by_cases hyu : y ≤ uStar
    · simp only [phiEnvDeriv, hxu, hyu, ↓reduceIte]
      have h1 : x ^ 2 * Real.sqrt (1 - x ^ 2) ≤ y ^ 2 * Real.sqrt (1 - y ^ 2) :=
        monotoneOn_u_sq_sqrt ⟨hx.1, hxu⟩ ⟨hy.1, hyu⟩ hxy
      have hx0 : 0 < x := hx.1
      have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hx_pos : 0 < x ^ 2 * Real.sqrt (1 - x ^ 2) := by positivity
      have hinv : 1 / (y ^ 2 * Real.sqrt (1 - y ^ 2)) ≤ 1 / (x ^ 2 * Real.sqrt (1 - x ^ 2)) :=
        one_div_le_one_div_of_le hx_pos h1
      linarith
    · simp only [phiEnvDeriv, hxu, hyu, ↓reduceIte]
      have h1 : x ^ 2 * Real.sqrt (1 - x ^ 2) ≤ uStar ^ 2 * Real.sqrt (1 - uStar ^ 2) :=
        monotoneOn_u_sq_sqrt ⟨hx.1, hxu⟩ ⟨uStar_pos, le_rfl⟩ hxu
      have hx0 : 0 < x := hx.1
      have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hx_pos : 0 < x ^ 2 * Real.sqrt (1 - x ^ 2) := by positivity
      have hinv : 1 / (uStar ^ 2 * Real.sqrt (1 - uStar ^ 2)) ≤
          1 / (x ^ 2 * Real.sqrt (1 - x ^ 2)) :=
        one_div_le_one_div_of_le hx_pos h1
      linarith [phiEnvDeriv_match_at_uStar]
  · have hyu : ¬ y ≤ uStar := fun h => hxu (le_trans hxy h)
    simp [phiEnvDeriv, hxu, hyu]

lemma convexOn_phiEnv : ConvexOn ℝ (Set.Ioc 0 1) phiEnv := by
  refine ⟨convex_Ioc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  wlog hxy : x ≤ y generalizing x y a b
  · have h := this hy hx hb ha (by linarith) hb_pos ha_pos (le_of_not_ge hxy)
    simpa [add_comm] using h
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · have hax : a * x + b * x = x := by
      calc a * x + b * x = (a + b) * x := by ring
        _ = x := by rw [hab, one_mul]
    have haf : a * phiEnv x + b * phiEnv x = phiEnv x := by
      calc a * phiEnv x + b * phiEnv x = (a + b) * phiEnv x := by ring
        _ = phiEnv x := by rw [hab, one_mul]
    simp [hax, haf]
  set z := a * x + b * y
  have hxz : x < z := by
    calc x = (a + b) * x := by rw [hab, one_mul]
      _ = a * x + b * x := by ring
      _ < a * x + b * y := by nlinarith
  have hzy : z < y := by
    calc a * x + b * y < a * y + b * y := by nlinarith
      _ = (a + b) * y := by ring
      _ = y := by rw [hab, one_mul]
  have hcont_xz : ContinuousOn phiEnv (Set.Icc x z) :=
    continuousOn_phiEnv_Ioc.mono (fun t ht => ⟨lt_of_lt_of_le hx.1 ht.1, le_trans ht.2 (le_trans hzy.le hy.2)⟩)
  have hcont_zy : ContinuousOn phiEnv (Set.Icc z y) :=
    continuousOn_phiEnv_Ioc.mono (fun t ht => ⟨lt_of_lt_of_le hx.1 (le_trans hxz.le ht.1), le_trans ht.2 hy.2⟩)
  have hdiff_xz : DifferentiableOn ℝ phiEnv (Set.Ioo x z) := fun t ht =>
    (hasDerivAt_phiEnv (lt_trans hx.1 ht.1) (lt_of_lt_of_le (lt_trans ht.2 hzy) hy.2)).differentiableAt.differentiableWithinAt
  have hdiff_zy : DifferentiableOn ℝ phiEnv (Set.Ioo z y) := fun t ht =>
    (hasDerivAt_phiEnv (lt_trans hx.1 (lt_trans hxz ht.1)) (lt_of_lt_of_le ht.2 hy.2)).differentiableAt.differentiableWithinAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope phiEnv hxz hcont_xz hdiff_xz
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope phiEnv hzy hcont_zy hdiff_zy
  have hc₁_mem : c₁ ∈ Set.Ioo 0 1 := ⟨lt_trans hx.1 hc₁.1, lt_of_lt_of_le (lt_trans hc₁.2 hzy) hy.2⟩
  have hc₂_mem : c₂ ∈ Set.Ioo 0 1 := ⟨lt_trans hx.1 (lt_trans hxz hc₂.1), lt_of_lt_of_le hc₂.2 hy.2⟩
  rw [(hasDerivAt_phiEnv hc₁_mem.1 hc₁_mem.2).deriv] at hslope₁
  rw [(hasDerivAt_phiEnv hc₂_mem.1 hc₂_mem.2).deriv] at hslope₂
  have hmono : phiEnvDeriv c₁ ≤ phiEnvDeriv c₂ :=
    monotoneOn_phiEnvDeriv hc₁_mem hc₂_mem (le_of_lt (lt_trans hc₁.2 hc₂.1))
  rw [hslope₁, hslope₂] at hmono
  have hzx : z - x = b * (y - x) := by
    calc a * x + b * y - x = a * x + b * y - (a + b) * x := by rw [hab, one_mul]
      _ = b * (y - x) := by ring
  have hyz : y - z = a * (y - x) := by
    calc y - (a * x + b * y) = (a + b) * y - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (y - x) := by ring
  rw [hzx, hyz] at hmono
  have h1 : (phiEnv z - phiEnv x) * (a * (y - x)) ≤ (phiEnv y - phiEnv z) * (b * (y - x)) := by
    have hpos1 : 0 < b * (y - x) := by nlinarith
    have hpos2 : 0 < a * (y - x) := by nlinarith
    exact (div_le_div_iff₀ hpos1 hpos2).mp hmono
  have h2 : (a * (phiEnv z - phiEnv x) - b * (phiEnv y - phiEnv z)) * (y - x) ≤ 0 := by nlinarith
  have h3 : a * (phiEnv z - phiEnv x) - b * (phiEnv y - phiEnv z) ≤ 0 := by nlinarith
  simp only [smul_eq_mul]
  calc phiEnv (a * x + b * y) = (a + b) * phiEnv z := by rw [hab, one_mul]
    _ ≤ a * phiEnv x + b * phiEnv y := by linarith

lemma phiEnv_le_phiCoarea {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    phiEnv u ≤ phiCoarea u := by
  by_cases hle : u ≤ uStar
  · simp [phiEnv, hle]
  · simp only [phiEnv, hle, ↓reduceIte]
    unfold phiCoarea
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have h1u : 0 ≤ 1 - u := by linarith
    have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith
    rw [uStar_rpow_neg_five_halves]
    have hden_pos : 0 < uStar ^ 2 * Real.sqrt uStar := by
      have := uStar_pos
      positivity
    -- Algebraic factorization: uStar^5 * (1 + u) - u^2 * (1 - u) = (u - uStar)^2 * (u + uStar^3) ≥ 0
    have hpoly : u ^ 2 * (1 - u) ≤ uStar ^ 5 * (1 + u) := by
      have hsq : uStar ^ 2 = 1 - uStar := by linarith [uStar_sq_add]
      have hfac : uStar ^ 5 * (1 + u) - u ^ 2 * (1 - u) =
          (u - uStar) ^ 2 * (u + uStar ^ 3) := by
        have h3 : uStar ^ 3 = 2 * uStar - 1 := by
          calc uStar ^ 3 = uStar * uStar ^ 2 := by ring
            _ = uStar * (1 - uStar) := by rw [hsq]
            _ = uStar - uStar ^ 2 := by ring
            _ = uStar - (1 - uStar) := by rw [hsq]
            _ = 2 * uStar - 1 := by ring
        have h5 : uStar ^ 5 = 5 * uStar - 3 := by
          calc uStar ^ 5 = uStar ^ 2 * uStar ^ 3 := by ring
            _ = (1 - uStar) * (2 * uStar - 1) := by rw [hsq, h3]
            _ = -2 * uStar ^ 2 + 3 * uStar - 1 := by ring
            _ = -2 * (1 - uStar) + 3 * uStar - 1 := by rw [hsq]
            _ = 5 * uStar - 3 := by ring
        nlinarith [hsq, h3, h5]
      have hnn : 0 ≤ (u - uStar) ^ 2 * (u + uStar ^ 3) := by
        have := uStar_pos
        positivity
      linarith
    have hsq_le : ((uStar ^ 2 * Real.sqrt uStar)⁻¹ * (1 - u)) ^ 2 ≤
        (Real.sqrt (1 - u ^ 2) / u) ^ 2 := by
      rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt uStar_pos.le, div_pow, Real.sq_sqrt h1u2]
      have hpow5 : (uStar ^ 2) ^ 2 * uStar = uStar ^ 5 := by ring
      rw [hpow5]
      rw [inv_mul_eq_div, div_le_div_iff₀ (by have := uStar_pos; positivity) (by positivity)]
      have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [this]
      nlinarith [hpoly, h1u]
    have hL_nn : 0 ≤ (uStar ^ 2 * Real.sqrt uStar)⁻¹ * (1 - u) := by positivity
    have hR_nn : 0 ≤ Real.sqrt (1 - u ^ 2) / u := by positivity
    nlinarith

lemma strictMonoOn_perim_phiEnv {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun p => p * phiEnv (2 * a / p)) (Set.Ioi (2 * a)) := by
  set pStar := 2 * a / uStar
  have hpStar_gt : 2 * a < pStar := by
    dsimp [pStar]
    rw [lt_div_iff₀ uStar_pos]
    nlinarith [uStar_lt_one]
  have h_le_eq : ∀ p, 2 * a < p → p ≤ pStar →
      p * phiEnv (2 * a / p) = uStar ^ (-(5 : ℝ) / 2) * (p - 2 * a) := by
    intro p hp hle
    have hp0 : 0 < p := by linarith
    have hu : uStar ≤ 2 * a / p := by
      rw [le_div_iff₀ hp0]
      have := (le_div_iff₀ uStar_pos).mp hle
      linarith
    rcases eq_or_lt_of_le hu with heq | hlt
    · rw [← heq]
      simp only [phiEnv, le_rfl, ↓reduceIte]
      rw [← phiEnv_match_at_uStar]
      have hp_eq : p * uStar = 2 * a := by
        have := (div_eq_iff hp0.ne').mp heq.symm
        linarith
      calc p * (uStar ^ (-(5 : ℝ) / 2) * (1 - uStar))
          = uStar ^ (-(5 : ℝ) / 2) * (p - p * uStar) := by ring
        _ = uStar ^ (-(5 : ℝ) / 2) * (p - 2 * a) := by rw [hp_eq]
    · simp only [phiEnv, not_le.mpr hlt, ↓reduceIte]
      field_simp [hp0.ne']
  have h_ge_eq : ∀ p, pStar ≤ p →
      p * phiEnv (2 * a / p) = p * Real.sqrt (p ^ 2 - 4 * a ^ 2) / (2 * a) := by
    intro p hge
    have hp0 : 0 < p := by linarith
    have hu : 2 * a / p ≤ uStar := by
      rw [div_le_iff₀ hp0]
      have := (div_le_iff₀ uStar_pos).mp hge
      linarith
    simp only [phiEnv, hu, ↓reduceIte, phiCoarea]
    have hrad : 1 - (2 * a / p) ^ 2 = (p ^ 2 - 4 * a ^ 2) / p ^ 2 := by
      field_simp [hp0.ne']
      ring
    rw [hrad, Real.sqrt_div (by nlinarith : 0 ≤ p ^ 2 - 4 * a ^ 2), Real.sqrt_sq hp0.le]
    field_simp [hp0.ne', ha.ne']
  have h_mono_left : ∀ p₁ p₂, 2 * a < p₁ → p₁ < p₂ → p₂ ≤ pStar →
      p₁ * phiEnv (2 * a / p₁) < p₂ * phiEnv (2 * a / p₂) := by
    intro p₁ p₂ hp₁ h12 hp₂
    rw [h_le_eq p₁ hp₁ (le_trans h12.le hp₂), h_le_eq p₂ (lt_trans hp₁ h12) hp₂]
    have hpos : 0 < uStar ^ (-(5 : ℝ) / 2) := Real.rpow_pos_of_pos uStar_pos _
    nlinarith
  have h_mono_right : ∀ p₁ p₂, pStar ≤ p₁ → p₁ < p₂ →
      p₁ * phiEnv (2 * a / p₁) < p₂ * phiEnv (2 * a / p₂) := by
    intro p₁ p₂ hp₁ h12
    rw [h_ge_eq p₁ hp₁, h_ge_eq p₂ (le_trans hp₁ h12.le)]
    have hp₁0 : 0 < p₁ := by linarith
    have hp₂0 : 0 < p₂ := by linarith
    have hsq1 : 0 < p₁ ^ 2 - 4 * a ^ 2 := by nlinarith
    have hsq_lt : p₁ ^ 2 - 4 * a ^ 2 < p₂ ^ 2 - 4 * a ^ 2 := by nlinarith
    have hsqrt_lt : Real.sqrt (p₁ ^ 2 - 4 * a ^ 2) < Real.sqrt (p₂ ^ 2 - 4 * a ^ 2) :=
      Real.sqrt_lt_sqrt hsq1.le hsq_lt
    have hsqrt1_pos : 0 < Real.sqrt (p₁ ^ 2 - 4 * a ^ 2) := Real.sqrt_pos.mpr hsq1
    have hmul : p₁ * Real.sqrt (p₁ ^ 2 - 4 * a ^ 2) < p₂ * Real.sqrt (p₂ ^ 2 - 4 * a ^ 2) :=
      mul_lt_mul'' h12 hsqrt_lt hp₁0.le hsqrt1_pos.le
    exact div_lt_div_of_pos_right hmul (by linarith)
  intro p₁ hp₁ p₂ hp₂ h12
  by_cases h₂ : p₂ ≤ pStar
  · exact h_mono_left p₁ p₂ hp₁ h12 h₂
  · by_cases h₁ : pStar ≤ p₁
    · exact h_mono_right p₁ p₂ h₁ h12
    · exact lt_trans (h_mono_left p₁ pStar hp₁ (not_le.mp h₁) le_rfl)
        (h_mono_right pStar p₂ le_rfl (not_le.mp h₂))

/-- Theorem 1.3, Steps 2--3 (`C12`): Golden-ratio lower convex envelope `φ**` and
perimeter-monotonicity. -/
theorem thm_1_3_golden_envelope :
    uStar ^ 2 + uStar = 1 ∧
    0 < uStar ∧ uStar < Real.sqrt ((2 : ℝ) / 3) ∧ uStar < 1 ∧
    ContDiffOn ℝ 1 phiEnv (Set.Ioo 0 1) ∧
    ContinuousOn phiEnv (Set.Ioc 0 1) ∧
    ConvexOn ℝ (Set.Ioc 0 1) phiEnv ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) 1, phiEnv u ≤ phiCoarea u) ∧
    (∀ a : ℝ, 0 < a → StrictMonoOn (fun p => p * phiEnv (2 * a / p)) (Set.Ioi (2 * a))) :=
  ⟨uStar_sq_add, uStar_pos, uStar_lt_sqrt_two_thirds, uStar_lt_one,
   contDiffOn_one_phiEnv, continuousOn_phiEnv_Ioc, convexOn_phiEnv,
   fun _ hu => phiEnv_le_phiCoarea hu, fun _ ha => strictMonoOn_perim_phiEnv ha⟩

end LopezCMC.Proofs
