module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.Thresholds
public import LopezCMC.Defs.ExternalInputs
public import LopezCMC.Proofs.GoldenHeight
public import LopezCMC.Proofs.Circumradius
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Track B: Elementary Surface-Isoperimetry-Free Circumradius Threshold (Appendix C)

Proves `app_c_elem_circumradius_core` (C17) and `app_c_elem_circumradius_existence` (C18).
-/

namespace LopezCMC.Proofs

open LopezCMC

lemma continuousOn_Aseg :
    ContinuousOn Aseg (Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100)) := by
  unfold Aseg
  refine ContinuousOn.mul (continuousOn_id.pow 2) ?_
  refine ContinuousOn.add (continuousOn_const.sub continuousOn_betaCirc) ?_
  exact (Real.continuous_sin.comp_continuousOn continuousOn_betaCirc).mul
    (Real.continuous_cos.comp_continuousOn continuousOn_betaCirc)

lemma strictMonoOn_Aseg :
    StrictMonoOn Aseg (Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuousOn_Aseg
  intro s hs
  rw [interior_Icc] at hs
  obtain ⟨b', hb'_neg, hb'⟩ := hasDerivAt_betaCirc hs.1 hs.2.le
  have hβ := betaCirc_mem_Ioo ⟨hs.1.le, hs.2.le⟩
  have hs_pos : 0 < s := lt_trans (by positivity) hs.1
  have hsin_d : HasDerivAt (fun t => Real.sin (betaCirc t)) (Real.cos (betaCirc s) * b') s :=
    (Real.hasDerivAt_sin (betaCirc s)).comp s hb'
  have hcos_d : HasDerivAt (fun t => Real.cos (betaCirc t)) (-(Real.sin (betaCirc s)) * b') s :=
    (Real.hasDerivAt_cos (betaCirc s)).comp s hb'
  have hprod_d : HasDerivAt (fun t => Real.sin (betaCirc t) * Real.cos (betaCirc t))
      (Real.cos (betaCirc s) * b' * Real.cos (betaCirc s) +
        Real.sin (betaCirc s) * (-(Real.sin (betaCirc s)) * b')) s := hsin_d.mul hcos_d
  have hinner : HasDerivAt
      (fun t => Real.pi - betaCirc t + Real.sin (betaCirc t) * Real.cos (betaCirc t))
      (0 - b' + (Real.cos (betaCirc s) * b' * Real.cos (betaCirc s) +
        Real.sin (betaCirc s) * (-(Real.sin (betaCirc s)) * b'))) s :=
    ((hasDerivAt_const s Real.pi).sub hb').add hprod_d
  have hs2_d : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s ^ (2 - 1)) s := hasDerivAt_pow 2 s
  have hA : HasDerivAt Aseg
      (2 * s ^ (2 - 1) * (Real.pi - betaCirc s + Real.sin (betaCirc s) * Real.cos (betaCirc s)) +
        s ^ 2 * (0 - b' + (Real.cos (betaCirc s) * b' * Real.cos (betaCirc s) +
          Real.sin (betaCirc s) * (-(Real.sin (betaCirc s)) * b')))) s := hs2_d.mul hinner
  rw [hA.deriv]
  have hsin_pos : 0 < Real.sin (betaCirc s) :=
    Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos (betaCirc s) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩
  have hsq : Real.sin (betaCirc s) ^ 2 + Real.cos (betaCirc s) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (betaCirc s)
  have hinner_eq : 0 - b' + (Real.cos (betaCirc s) * b' * Real.cos (betaCirc s) +
      Real.sin (betaCirc s) * (-(Real.sin (betaCirc s)) * b')) =
      -2 * Real.sin (betaCirc s) ^ 2 * b' := by
    nlinarith [hsq]
  rw [hinner_eq]
  have hterm1 : 0 < 2 * s ^ (2 - 1) *
      (Real.pi - betaCirc s + Real.sin (betaCirc s) * Real.cos (betaCirc s)) := by
    have hpos_val : 0 < Real.pi - betaCirc s + Real.sin (betaCirc s) * Real.cos (betaCirc s) := by
      have : 0 < Real.sin (betaCirc s) * Real.cos (betaCirc s) := mul_pos hsin_pos hcos_pos
      linarith [hβ.2, Real.pi_pos]
    norm_num
    positivity
  have hterm2 : 0 < s ^ 2 * (-2 * Real.sin (betaCirc s) ^ 2 * b') := by
    have : 0 < -2 * Real.sin (betaCirc s) ^ 2 * b' := by
      have : 0 < Real.sin (betaCirc s) ^ 2 := sq_pos_of_pos hsin_pos
      nlinarith
    positivity
  linarith

private lemma Aseg_s0_lt : Aseg ((87693602 : ℝ) / 100000000) < Real.pi * Rmax ^ 2 := by
  have ⟨hpi_lo, hpi_hi⟩ := pi_tight_bounds
  have ⟨_, hs3_hi⟩ := sqrt3_tight_bounds
  have ⟨hRm_lo, _⟩ := Rmax_tight_bounds
  have hs_ge : Real.sqrt 3 / 2 ≤ (87693602 : ℝ) / 100000000 := by linarith
  have hbr := point_circ_bracket
    (s := (87693602 : ℝ) / 100000000)
    (sq1_lo := (480607133557 : ℝ) / 1000000000000)
    (sq1_hi := (240303566779 : ℝ) / 500000000000)
    (eta_lo := (195983799369 : ℝ) / 1000000000000)
    (eta_hi := (313574079 : ℝ) / 1600000000)
    (b_lo := (6540043863 : ℝ) / 10000000000)
    (b_hi := (1635010967 : ℝ) / 2500000000)
    (sb_lo := (4866954979 : ℝ) / 8000000000)
    (sb_hi := (121673874477 : ℝ) / 200000000000)
    (by norm_num) (by norm_num) hs_ge
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [cosSum, Nat.factorial])
    (by norm_num [cosSum, Nat.factorial])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Aseg
  have hcos_eq : Real.cos (betaCirc ((87693602 : ℝ) / 100000000)) =
      cCirc ((87693602 : ℝ) / 100000000) / ((87693602 : ℝ) / 100000000) := by
    unfold betaCirc
    have hbd := etaCirc_bounds ⟨hs_ge, by norm_num⟩
    have hc_pos : 0 < cCirc ((87693602 : ℝ) / 100000000) := by unfold cCirc; linarith [hbd.1]
    exact Real.cos_arccos (by linarith [div_pos hc_pos (by norm_num : (0 : ℝ) < (87693602 : ℝ) / 100000000)])
      ((div_lt_one (by norm_num)).mpr hbd.2.2.2).le
  rw [hcos_eq]
  have hprod_lt : Real.sin (betaCirc ((87693602 : ℝ) / 100000000)) *
      (cCirc ((87693602 : ℝ) / 100000000) / ((87693602 : ℝ) / 100000000)) <
      ((121673874477 : ℝ) / 200000000000) *
      (((1 / 2 : ℝ) + (313574079 : ℝ) / 1600000000) / ((87693602 : ℝ) / 100000000)) := by
    have hsin_nn : 0 ≤ Real.sin (betaCirc ((87693602 : ℝ) / 100000000)) := by
      linarith [hbr.2.2.2.2.1]
    have hrat_nn : 0 ≤ cCirc ((87693602 : ℝ) / 100000000) / ((87693602 : ℝ) / 100000000) := by
      linarith [hbr.1]
    exact mul_lt_mul'' hbr.2.2.2.2.2 hbr.2.1 hsin_nn hrat_nn
  have h1 : ((87693602 : ℝ) / 100000000) ^ 2 *
      (Real.pi - betaCirc ((87693602 : ℝ) / 100000000) +
        Real.sin (betaCirc ((87693602 : ℝ) / 100000000)) *
          (cCirc ((87693602 : ℝ) / 100000000) / ((87693602 : ℝ) / 100000000))) <
      ((87693602 : ℝ) / 100000000) ^ 2 *
      ((3141592653591 : ℝ) / 1000000000000 - (6540043863 : ℝ) / 10000000000 +
        ((121673874477 : ℝ) / 200000000000) *
          (((1 / 2 : ℝ) + (313574079 : ℝ) / 1600000000) / ((87693602 : ℝ) / 100000000))) := by
    nlinarith [hbr.2.2.1, hprod_lt]
  have h2 : ((87693602 : ℝ) / 100000000) ^ 2 *
      ((3141592653591 : ℝ) / 1000000000000 - (6540043863 : ℝ) / 10000000000 +
        ((121673874477 : ℝ) / 200000000000) *
          (((1 / 2 : ℝ) + (313574079 : ℝ) / 1600000000) / ((87693602 : ℝ) / 100000000))) <
      ((785398163397 : ℝ) / 250000000000) * ((10658894247 : ℝ) / 12500000000) ^ 2 := by norm_num
  have hRm2_gt : ((10658894247 : ℝ) / 12500000000) ^ 2 < Rmax ^ 2 := by nlinarith [Rmax_pos]
  have h3 : ((785398163397 : ℝ) / 250000000000) * ((10658894247 : ℝ) / 12500000000) ^ 2 <
      Real.pi * Rmax ^ 2 := mul_lt_mul'' hpi_lo hRm2_gt (by norm_num) (by positivity)
  linarith

private lemma Aseg_s1_gt : Real.pi * Rmax ^ 2 < Aseg ((87693603 : ℝ) / 100000000) := by
  have ⟨hpi_lo, hpi_hi⟩ := pi_tight_bounds
  have ⟨_, hs3_hi⟩ := sqrt3_tight_bounds
  have ⟨_, hRm_hi⟩ := Rmax_tight_bounds
  have hs_ge : Real.sqrt 3 / 2 ≤ (87693603 : ℝ) / 100000000 := by linarith
  have hbr := point_circ_bracket
    (s := (87693603 : ℝ) / 100000000)
    (sq1_lo := (480607115311 : ℝ) / 1000000000000)
    (sq1_hi := (30037944707 : ℝ) / 62500000000)
    (eta_lo := (195983890663 : ℝ) / 1000000000000)
    (eta_hi := (195983890669 : ℝ) / 1000000000000)
    (b_lo := (6540042301 : ℝ) / 10000000000)
    (b_hi := (3270021153 : ℝ) / 5000000000)
    (sb_lo := (60836924837 : ℝ) / 100000000000)
    (sb_hi := (30418462419 : ℝ) / 50000000000)
    (by norm_num) (by norm_num) hs_ge
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith)
    (by norm_num [cosSum, Nat.factorial])
    (by norm_num [cosSum, Nat.factorial])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Aseg
  have hcos_eq : Real.cos (betaCirc ((87693603 : ℝ) / 100000000)) =
      cCirc ((87693603 : ℝ) / 100000000) / ((87693603 : ℝ) / 100000000) := by
    unfold betaCirc
    have hbd := etaCirc_bounds ⟨hs_ge, by norm_num⟩
    have hc_pos : 0 < cCirc ((87693603 : ℝ) / 100000000) := by unfold cCirc; linarith [hbd.1]
    exact Real.cos_arccos (by linarith [div_pos hc_pos (by norm_num : (0 : ℝ) < (87693603 : ℝ) / 100000000)])
      ((div_lt_one (by norm_num)).mpr hbd.2.2.2).le
  rw [hcos_eq]
  have hprod_gt : ((60836924837 : ℝ) / 100000000000) *
      (((1 / 2 : ℝ) + (195983890663 : ℝ) / 1000000000000) / ((87693603 : ℝ) / 100000000)) <
      Real.sin (betaCirc ((87693603 : ℝ) / 100000000)) *
      (cCirc ((87693603 : ℝ) / 100000000) / ((87693603 : ℝ) / 100000000)) :=
    mul_lt_mul'' hbr.2.2.2.2.1 hbr.1 (by norm_num) (by norm_num)
  have h1 : ((87693603 : ℝ) / 100000000) ^ 2 *
      ((785398163397 : ℝ) / 250000000000 - (3270021153 : ℝ) / 5000000000 +
        ((60836924837 : ℝ) / 100000000000) *
          (((1 / 2 : ℝ) + (195983890663 : ℝ) / 1000000000000) / ((87693603 : ℝ) / 100000000))) <
      ((87693603 : ℝ) / 100000000) ^ 2 *
      (Real.pi - betaCirc ((87693603 : ℝ) / 100000000) +
        Real.sin (betaCirc ((87693603 : ℝ) / 100000000)) *
          (cCirc ((87693603 : ℝ) / 100000000) / ((87693603 : ℝ) / 100000000))) := by
    nlinarith [hbr.2.2.2.1, hprod_gt]
  have h2 : ((3141592653591 : ℝ) / 1000000000000) * ((85271153977 : ℝ) / 100000000000) ^ 2 <
      ((87693603 : ℝ) / 100000000) ^ 2 *
      ((785398163397 : ℝ) / 250000000000 - (3270021153 : ℝ) / 5000000000 +
        ((60836924837 : ℝ) / 100000000000) *
          (((1 / 2 : ℝ) + (195983890663 : ℝ) / 1000000000000) / ((87693603 : ℝ) / 100000000))) := by
    norm_num
  have hRm2_lt : Rmax ^ 2 < ((85271153977 : ℝ) / 100000000000) ^ 2 := by nlinarith [Rmax_pos]
  have h3 : Real.pi * Rmax ^ 2 <
      ((3141592653591 : ℝ) / 1000000000000) * ((85271153977 : ℝ) / 100000000000) ^ 2 :=
    mul_lt_mul'' hpi_hi hRm2_lt Real.pi_pos.le (sq_nonneg _)
  linarith

lemma hasDerivAt_AsegAt {s xp : ℝ} (hs : 0 < s) (hxp : xp ∈ Set.Ioo (-s) 0) :
    HasDerivAt (AsegAt s) (-2 * Real.sqrt (s ^ 2 - xp ^ 2)) xp ∧
    -2 * s ≤ -2 * Real.sqrt (s ^ 2 - xp ^ 2) ∧
    -2 * Real.sqrt (s ^ 2 - xp ^ 2) ≤ 0 := by
  have hrat_pos : 0 < -xp / s := div_pos (by linarith [hxp.2]) hs
  have hrat_lt : -xp / s < 1 := (div_lt_one hs).mpr (by linarith [hxp.1])
  set β := Real.arccos (-xp / s)
  have hβ_pos : 0 < β := Real.arccos_pos.mpr hrat_lt
  have hβ_lt : β < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hrat_pos
  have hsin_eq : Real.sin β = Real.sqrt (1 - (-xp / s) ^ 2) := Real.sin_arccos _
  have hsin_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith [Real.pi_pos])
  have harg : HasDerivAt (fun t : ℝ => -t / s) (-1 / s) xp := by
    simpa using (hasDerivAt_id' xp).neg.div_const s
  have harc : HasDerivAt (fun t : ℝ => Real.arccos (-t / s))
      (-(1 / Real.sqrt (1 - (-xp / s) ^ 2)) * (-1 / s)) xp :=
    HasDerivAt.comp (h₂ := Real.arccos) xp (Real.hasDerivAt_arccos (x := -xp / s) (by linarith) hrat_lt.ne) harg
  set b' := -(1 / Real.sqrt (1 - (-xp / s) ^ 2)) * (-1 / s)
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.arccos (-t / s)))
      (Real.cos β * b') xp := HasDerivAt.comp (h₂ := Real.sin) xp (Real.hasDerivAt_sin β) harc
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.arccos (-t / s)))
      (-(Real.sin β) * b') xp := HasDerivAt.comp (h₂ := Real.cos) xp (Real.hasDerivAt_cos β) harc
  have hprod : HasDerivAt
      (fun t : ℝ => Real.sin (Real.arccos (-t / s)) * Real.cos (Real.arccos (-t / s)))
      (Real.cos β * b' * Real.cos β + Real.sin β * (-(Real.sin β) * b')) xp := hsin.mul hcos
  have hinner := ((hasDerivAt_const xp Real.pi).sub harc).add hprod
  have hA : HasDerivAt (AsegAt s)
      (s ^ 2 * (0 - b' + (Real.cos β * b' * Real.cos β + Real.sin β * (-(Real.sin β) * b')))) xp :=
    hinner.const_mul (s ^ 2)
  have hderiv_eq : s ^ 2 * (0 - b' + (Real.cos β * b' * Real.cos β +
      Real.sin β * (-(Real.sin β) * b'))) = -2 * Real.sqrt (s ^ 2 - xp ^ 2) := by
    have hsq : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
    have h1 : 0 - b' + (Real.cos β * b' * Real.cos β + Real.sin β * (-(Real.sin β) * b')) =
        -2 * Real.sin β ^ 2 * b' := by
      calc 0 - b' + (Real.cos β * b' * Real.cos β + Real.sin β * (-(Real.sin β) * b'))
          = (Real.cos β ^ 2 - Real.sin β ^ 2 - 1) * b' := by ring
        _ = (Real.cos β ^ 2 - Real.sin β ^ 2 - (Real.sin β ^ 2 + Real.cos β ^ 2)) * b' := by rw [hsq]
        _ = -2 * Real.sin β ^ 2 * b' := by ring
    rw [h1]
    dsimp [b']
    rw [← hsin_eq]
    have h2 : s ^ 2 * (-2 * Real.sin β ^ 2 * (-(1 / Real.sin β) * (-1 / s))) =
        -2 * (s * Real.sin β) := by
      field_simp [hs.ne', hsin_pos.ne']
    rw [h2, hsin_eq]
    have hrad : 1 - (-xp / s) ^ 2 = (s ^ 2 - xp ^ 2) / s ^ 2 := by
      field_simp [hs.ne']
    rw [hrad, Real.sqrt_div (by nlinarith [hxp.1, hxp.2]), Real.sqrt_sq hs.le]
    field_simp [hs.ne']
  have hsq_le : Real.sqrt (s ^ 2 - xp ^ 2) ≤ s := by
    have := Real.sqrt_le_sqrt (show s ^ 2 - xp ^ 2 ≤ s ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hs.le] at this
  have hsq_nn : 0 ≤ Real.sqrt (s ^ 2 - xp ^ 2) := Real.sqrt_nonneg _
  exact ⟨hA.congr_deriv hderiv_eq, by linarith, by linarith⟩

/-- Appendix C (`C17`): Elementary surface-isoperimetry-free circumradius threshold
`R_crit,elem ∈ (0.87693602, 0.87693603) > √3/2` and exact area derivative. -/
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
  have ⟨_, hs3_hi⟩ := sqrt3_tight_bounds
  have hs0_gt : Real.sqrt 3 / 2 < (87693602 : ℝ) / 100000000 := by linarith
  have hs1_lt : (87693603 : ℝ) / 100000000 < (89 : ℝ) / 100 := by norm_num
  have hsub : Set.Icc ((87693602 : ℝ) / 100000000) ((87693603 : ℝ) / 100000000) ⊆
      Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100) :=
    fun t ht => ⟨le_trans hs0_gt.le ht.1, le_trans ht.2 hs1_lt.le⟩
  have hcont_sub := continuousOn_Aseg.mono hsub
  have hivt := intermediate_value_Icc
    (by norm_num : (87693602 : ℝ) / 100000000 ≤ (87693603 : ℝ) / 100000000) hcont_sub
  obtain ⟨R0, hR0_mem, hR0_eq⟩ := hivt ⟨Aseg_s0_lt.le, Aseg_s1_gt.le⟩
  have hR0_ioo : R0 ∈ Set.Ioo (Real.sqrt 3 / 2) ((89 : ℝ) / 100) :=
    ⟨lt_of_lt_of_le hs0_gt hR0_mem.1, lt_of_le_of_lt hR0_mem.2 hs1_lt⟩
  refine ⟨strictMonoOn_Aseg, ?_, ?_, fun _ hs _ hxp => hasDerivAt_AsegAt hs hxp⟩
  · refine ⟨R0, ⟨hR0_ioo, hR0_eq⟩, fun R' ⟨hR'_ioo, hR'_eq⟩ => ?_⟩
    exact strictMonoOn_Aseg.injOn ⟨hR'_ioo.1.le, hR'_ioo.2.le⟩
      ⟨hR0_ioo.1.le, hR0_ioo.2.le⟩ (hR'_eq.trans hR0_eq.symm)
  · intro R_elem hRe_ioo hRe_eq
    refine ⟨hRe_ioo.1, ?_, ?_⟩
    · by_contra hle
      have := strictMonoOn_Aseg.monotoneOn ⟨hRe_ioo.1.le, hRe_ioo.2.le⟩
        ⟨hs0_gt.le, by norm_num⟩ (not_lt.mp hle)
      linarith [Aseg_s0_lt]
    · by_contra hle
      have := strictMonoOn_Aseg.monotoneOn ⟨by linarith, hs1_lt.le⟩
        ⟨hRe_ioo.1.le, hRe_ioo.2.le⟩ (not_lt.mp hle)
      linarith [Aseg_s1_gt]

/-- Appendix C (`C18`): Elementary circumradius existence given the surface-isoperimetry-free
bridge. -/
theorem app_c_elem_circumradius_existence (Ω : Set (ℝ × ℝ)) (R R_elem : ℝ)
    (hR_elem_mem : R_elem ∈ Set.Ioo (Real.sqrt 3 / 2) ((89 : ℝ) / 100))
    (hR_elem_eq : Aseg R_elem = Real.pi * Rmax ^ 2)
    (hR_pos : 0 < R) (hR_lt : R < R_elem)
    (hBridge : ElemCircumradiusBridgeProp Ω R) :
    HasClassicalCMC1 Ω := by
  have hR_lt89 : R < (89 : ℝ) / 100 := lt_trans hR_lt hR_elem_mem.2
  set m := max R (Real.sqrt 3 / 2)
  have hm_lt : m < R_elem := max_lt hR_lt hR_elem_mem.1
  have hm_mem : m ∈ Set.Icc (Real.sqrt 3 / 2) ((89 : ℝ) / 100) :=
    ⟨le_max_right _ _, le_trans hm_lt.le hR_elem_mem.2.le⟩
  have hA_lt : Aseg m < Real.pi * Rmax ^ 2 := by
    rw [← hR_elem_eq]
    exact strictMonoOn_Aseg hm_mem ⟨hR_elem_mem.1.le, hR_elem_mem.2.le⟩ hm_lt
  set ε₀ := (Real.pi * Rmax ^ 2 - Aseg m) / 2
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
  set δ₂ := min (ε₀ / (2 * R)) ((1 : ℝ) / 4)
  have hδ₂_pos : 0 < δ₂ := lt_min (div_pos hε₀_pos (by linarith)) (by norm_num)
  have hδ₂_lt : δ₂ < (1 / 2 : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine hBridge hR_pos hR_lt89 ⟨ε₀, hε₀_pos, δ₂, hδ₂_pos, ?_, ?_⟩
  · dsimp [ε₀, m]; linarith
  · intro s hs0 hsR
    exact uniform_slice_ceiling hR_pos hR_lt89 hδ₂_pos hδ₂_lt hs0 hsR

end LopezCMC.Proofs
