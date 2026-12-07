module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.Thresholds
public import LopezCMC.Defs.ExternalInputs
public import LopezCMC.Proofs.GoldenEnvelope
public import LopezCMC.Proofs.BarriersAndBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Track B: Golden-Ratio Coarea Height Bound, `R_max` Certificate, & Area Existence (Theorem 1.3)

Proves `thm_1_3_golden_height_and_rmax` (C13), `thm_1_3_golden_existence` (C14),
and `sec_1_isoperimetric_chain` (C20).
-/

namespace LopezCMC.Proofs

open LopezCMC

/-! ### Part 1: Antiderivative and Integral `∫₀^R (φ**(r))⁻¹ dr = Ψ(R)` -/

lemma psiHeight_zero : psiHeight 0 = 0 := by
  simp [psiHeight, le_of_lt uStar_pos]

lemma psiHeight_match_at_uStar :
    1 - Real.sqrt uStar + uStar ^ ((5 : ℝ) / 2) * Real.log (uStar ^ 2 / (1 - uStar)) =
      1 - Real.sqrt (1 - uStar ^ 2) := by
  rw [one_sub_uStar_sq, one_sub_uStar, div_self (pow_ne_zero 2 uStar_pos.ne'),
    Real.log_one, mul_zero, add_zero]

lemma hasDerivAt_psiHeight_left {r : ℝ} (hr1 : r < 1) (hr0 : -1 < r) :
    HasDerivAt (fun t : ℝ => 1 - Real.sqrt (1 - t ^ 2)) (r / Real.sqrt (1 - r ^ 2)) r := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1r
  have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * r ^ (2 - 1)) r :=
    (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((0 - 2 * r ^ (2 - 1)) / (2 * Real.sqrt (1 - r ^ 2))) r :=
    hsub.sqrt h1r.ne'
  have htot := (hasDerivAt_const r (1 : ℝ)).sub hsqrt
  refine htot.congr_deriv ?_
  set s := Real.sqrt (1 - r ^ 2)
  field_simp [hsq_pos.ne']
  norm_num

lemma hasDerivAt_psiHeight_right {r : ℝ} (hr1 : r < 1) :
    HasDerivAt
      (fun t : ℝ => 1 - Real.sqrt uStar + uStar ^ ((5 : ℝ) / 2) * Real.log (uStar ^ 2 / (1 - t)))
      (uStar ^ ((5 : ℝ) / 2) / (1 - r)) r := by
  have h1r : 0 < 1 - r := by linarith
  have hu2 : 0 < uStar ^ 2 := pow_pos uStar_pos 2
  have hdiv : HasDerivAt (fun t : ℝ => uStar ^ 2 / (1 - t))
      ((0 * (1 - r) - uStar ^ 2 * (0 - 1)) / (1 - r) ^ 2) r :=
    (hasDerivAt_const r (uStar ^ 2)).div
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)) h1r.ne'
  have hq_ne : uStar ^ 2 / (1 - r) ≠ 0 := div_ne_zero hu2.ne' h1r.ne'
  have hlog : HasDerivAt (fun t : ℝ => Real.log (uStar ^ 2 / (1 - t)))
      (((0 * (1 - r) - uStar ^ 2 * (0 - 1)) / (1 - r) ^ 2) / (uStar ^ 2 / (1 - r))) r :=
    hdiv.log hq_ne
  have htot := (hasDerivAt_const r (1 - Real.sqrt uStar)).add
    (hlog.const_mul (uStar ^ ((5 : ℝ) / 2)))
  refine htot.congr_deriv ?_
  have hu : uStar ≠ 0 := uStar_pos.ne'
  field_simp [hu, h1r.ne']
  ring

lemma phiEnv_inv_at_uStar :
    (phiEnv uStar)⁻¹ = Real.sqrt uStar := by
  simp only [phiEnv, le_rfl, ↓reduceIte, phiCoarea, one_sub_uStar_sq]
  rw [inv_div]
  have hsq : Real.sqrt uStar ≠ 0 := (Real.sqrt_pos.mpr uStar_pos).ne'
  have hsq2 : Real.sqrt uStar ^ 2 = uStar := Real.sq_sqrt uStar_pos.le
  field_simp [hsq]
  linarith [hsq2]

lemma hasDerivAt_psiHeight {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasDerivAt psiHeight (phiEnv r)⁻¹ r := by
  rcases lt_trichotomy r uStar with hlt | rfl | hgt
  · have heq : psiHeight =ᶠ[nhds r] (fun t => 1 - Real.sqrt (1 - t ^ 2)) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      simp [psiHeight, le_of_lt ht]
    have hd := (hasDerivAt_psiHeight_left hr1 (by linarith)).congr_of_eventuallyEq heq
    refine hd.congr_deriv ?_
    simp only [phiEnv, le_of_lt hlt, ↓reduceIte, phiCoarea, inv_div]
  · have hleft : HasDerivWithinAt psiHeight (Real.sqrt uStar) (Set.Iic uStar) uStar := by
      have hd := (hasDerivAt_psiHeight_left hr1 (by linarith)).hasDerivWithinAt (s := Set.Iic uStar)
      have hderiv : uStar / Real.sqrt (1 - uStar ^ 2) = Real.sqrt uStar := by
        rw [one_sub_uStar_sq]
        have hsq : Real.sqrt uStar ≠ 0 := (Real.sqrt_pos.mpr uStar_pos).ne'
        have hsq2 : Real.sqrt uStar ^ 2 = uStar := Real.sq_sqrt uStar_pos.le
        field_simp [hsq]
        linarith [hsq2]
      rw [hderiv] at hd
      refine hd.congr (fun t ht => ?_) ?_
      · simp [psiHeight, Set.mem_Iic.mp ht]
      · simp [psiHeight]
    have hright : HasDerivWithinAt psiHeight (Real.sqrt uStar) (Set.Ici uStar) uStar := by
      have hd := (hasDerivAt_psiHeight_right hr1).hasDerivWithinAt (s := Set.Ici uStar)
      have hderiv : uStar ^ ((5 : ℝ) / 2) / (1 - uStar) = Real.sqrt uStar := by
        rw [uStar_rpow_five_halves, one_sub_uStar]
        have hu : uStar ≠ 0 := uStar_pos.ne'
        field_simp [hu]
      rw [hderiv] at hd
      refine hd.congr (fun t ht => ?_) ?_
      · rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt'
        · simp [psiHeight, psiHeight_match_at_uStar]
        · simp [psiHeight, not_le.mpr hlt']
      · simp [psiHeight, psiHeight_match_at_uStar]
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    rwa [phiEnv_inv_at_uStar]
  · have heq : psiHeight =ᶠ[nhds r]
        (fun t => 1 - Real.sqrt uStar + uStar ^ ((5 : ℝ) / 2) * Real.log (uStar ^ 2 / (1 - t))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      simp [psiHeight, not_le.mpr ht]
    have hd := (hasDerivAt_psiHeight_right hr1).congr_of_eventuallyEq heq
    refine hd.congr_deriv ?_
    simp only [phiEnv, not_le.mpr hgt, ↓reduceIte, mul_inv]
    rw [uStar_rpow_neg_five_halves, inv_inv, ← uStar_rpow_five_halves, div_eq_mul_inv]

lemma continuousOn_phiEnv_inv {R : ℝ} (hR : R < 1) :
    ContinuousOn (fun r => (phiEnv r)⁻¹) (Set.Icc 0 R) := by
  intro r hr
  have hr1 : r < 1 := lt_of_le_of_lt hr.2 hR
  rcases lt_trichotomy r uStar with hlt | rfl | hgt
  · have heq : (fun t => (phiEnv t)⁻¹) =ᶠ[nhds r] (fun t => t / Real.sqrt (1 - t ^ 2)) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      simp [phiEnv, le_of_lt ht, phiCoarea, inv_div]
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr1]
    have hden : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
    have hc : ContinuousAt (fun t : ℝ => t / Real.sqrt (1 - t ^ 2)) r := by
      fun_prop (disch := exact hden)
    exact (hc.congr heq.symm).continuousWithinAt
  · have hc_left : ContinuousWithinAt (fun t => (phiEnv t)⁻¹) (Set.Iic uStar) uStar := by
      have h1u : 0 < 1 - uStar ^ 2 := by linarith [one_sub_uStar_sq, uStar_pos]
      have hden : Real.sqrt (1 - uStar ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
      have hc : ContinuousAt (fun t : ℝ => t / Real.sqrt (1 - t ^ 2)) uStar := by
        fun_prop (disch := exact hden)
      refine hc.continuousWithinAt.congr (fun t ht => ?_) ?_
      · simp [phiEnv, Set.mem_Iic.mp ht, phiCoarea, inv_div]
      · simp [phiEnv, phiCoarea, inv_div]
    have hc_right : ContinuousWithinAt (fun t => (phiEnv t)⁻¹) (Set.Ici uStar) uStar := by
      have h1u : 0 < 1 - uStar := by linarith [uStar_lt_one]
      have hc : ContinuousAt (fun t : ℝ => uStar ^ ((5 : ℝ) / 2) / (1 - t)) uStar := by
        fun_prop (disch := linarith)
      refine hc.continuousWithinAt.congr (fun t ht => ?_) ?_
      · rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt'
        · rw [phiEnv_inv_at_uStar, uStar_rpow_five_halves, one_sub_uStar]
          have hu : uStar ≠ 0 := uStar_pos.ne'
          field_simp [hu]
        · simp only [phiEnv, not_le.mpr hlt', ↓reduceIte, mul_inv]
          rw [uStar_rpow_neg_five_halves, inv_inv, ← uStar_rpow_five_halves, ← div_eq_mul_inv]
      · rw [phiEnv_inv_at_uStar, uStar_rpow_five_halves, one_sub_uStar]
        have hu : uStar ≠ 0 := uStar_pos.ne'
        field_simp [hu]
    have hunion := hc_left.union hc_right
    rw [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
    exact hunion.continuousWithinAt
  · have heq : (fun t => (phiEnv t)⁻¹) =ᶠ[nhds r] (fun t => uStar ^ ((5 : ℝ) / 2) / (1 - t)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      simp only [phiEnv, not_le.mpr ht, ↓reduceIte, mul_inv]
      rw [uStar_rpow_neg_five_halves, inv_inv, ← uStar_rpow_five_halves, ← div_eq_mul_inv]
    have h1r : 0 < 1 - r := by linarith
    have hc : ContinuousAt (fun t : ℝ => uStar ^ ((5 : ℝ) / 2) / (1 - t)) r := by
      fun_prop (disch := linarith)
    exact (hc.congr heq.symm).continuousWithinAt

lemma integral_phiEnv_inv_eq_psiHeight {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ∫ r in (0 : ℝ)..R, (phiEnv r)⁻¹ = psiHeight R := by
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt psiHeight (phiEnv r)⁻¹ r := by
    intro r hr
    rw [Set.uIcc_of_le hR0.le] at hr
    exact hasDerivAt_psiHeight hr.1 (lt_of_le_of_lt hr.2 hR1)
  have hint : IntervalIntegrable (fun r => (phiEnv r)⁻¹) MeasureTheory.volume 0 R :=
    (continuousOn_phiEnv_inv hR1).intervalIntegrable_of_Icc hR0.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, psiHeight_zero, sub_zero]

lemma phiEnv_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < phiEnv r := by
  by_cases hle : r ≤ uStar
  · simp only [phiEnv, hle, ↓reduceIte, phiCoarea]
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  · simp only [phiEnv, hle, ↓reduceIte]
    have h1 : 0 < uStar ^ (-(5 : ℝ) / 2) := Real.rpow_pos_of_pos uStar_pos _
    have h2 : 0 < 1 - r := by linarith
    positivity

lemma strictMonoOn_psiHeight : StrictMonoOn psiHeight (Set.Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · exact fun r hr => (hasDerivAt_psiHeight hr.1.le hr.2).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(hasDerivAt_psiHeight hr.1.le hr.2).deriv]
    exact inv_pos.mpr (phiEnv_pos hr.1 hr.2)

/-! ### Part 2: Monotone-Area Coarea ODE Height Bound `M ≤ Ψ(R)` -/

lemma coarea_ode_height_bound {R M : ℝ} {a : ℝ → ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hM0 : 0 < M)
    (ha_cont : ContinuousOn a (Set.Icc 0 M))
    (ha_anti : AntitoneOn a (Set.Icc 0 M))
    (ha0 : a 0 = Real.pi * R ^ 2) (haM : a M = 0)
    (ha_pos : ∀ t ∈ Set.Ico 0 M, 0 < a t)
    (ha_ode : ∀ t ∈ Set.Ioo 0 M,
      DifferentiableAt ℝ a t ∧
      2 * Real.sqrt (Real.pi * a t) * phiEnv (Real.sqrt (a t / Real.pi)) ≤ -(deriv a t)) :
    M ≤ psiHeight R := by
  set G : ℝ → ℝ := fun t => psiHeight (Real.sqrt (a t / Real.pi)) + t
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_le : ∀ t ∈ Set.Icc 0 M, a t ≤ Real.pi * R ^ 2 := fun t ht => by
    have := ha_anti ⟨le_rfl, hM0.le⟩ ht ht.1
    linarith
  have ha_nn : ∀ t ∈ Set.Icc 0 M, 0 ≤ a t := fun t ht => by
    have := ha_anti ht ⟨hM0.le, le_rfl⟩ ht.2
    linarith
  have hsqrt_mem : ∀ t ∈ Set.Icc 0 M, Real.sqrt (a t / Real.pi) ∈ Set.Ico (0 : ℝ) 1 := by
    intro t ht
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have h1 : a t / Real.pi ≤ R ^ 2 := by
      rw [div_le_iff₀ hpi]
      linarith [ha_le t ht]
    have h2 : Real.sqrt (a t / Real.pi) ≤ R := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hR0.le] at this
    linarith
  have hpsi_cont : ContinuousOn psiHeight (Set.Ico 0 1) :=
    fun r hr => (hasDerivAt_psiHeight hr.1 hr.2).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn G (Set.Icc 0 M) := by
    refine ContinuousOn.add ?_ continuousOn_id
    refine hpsi_cont.comp ?_ (fun t ht => hsqrt_mem t ht)
    exact Real.continuous_sqrt.comp_continuousOn (ha_cont.div_const Real.pi)
  have hG_deriv : ∀ t ∈ Set.Ioo 0 M,
      HasDerivAt G ((phiEnv (Real.sqrt (a t / Real.pi)))⁻¹ *
        (deriv a t / (2 * Real.sqrt (Real.pi * a t))) + 1) t := by
    intro t ht
    have hdiff := (ha_ode t ht).1.hasDerivAt
    have hat_pos : 0 < a t := ha_pos t ⟨ht.1.le, ht.2⟩
    have hdiv_pos : 0 < a t / Real.pi := div_pos hat_pos hpi
    have h1 : HasDerivAt (fun s => a s / Real.pi) (deriv a t / Real.pi) t :=
      hdiff.div_const Real.pi
    have h2 : HasDerivAt (fun s => Real.sqrt (a s / Real.pi))
        ((deriv a t / Real.pi) / (2 * Real.sqrt (a t / Real.pi))) t :=
      h1.sqrt hdiv_pos.ne'
    have h2' : HasDerivAt (fun s => Real.sqrt (a s / Real.pi))
        (deriv a t / (2 * Real.sqrt (Real.pi * a t))) t := by
      refine h2.congr_deriv ?_
      rw [Real.sqrt_div hat_pos.le, Real.sqrt_mul hpi.le]
      have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hsqa : Real.sqrt (a t) ≠ 0 := (Real.sqrt_pos.mpr hat_pos).ne'
      have hsqpi2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
      field_simp [hpi.ne', hsqpi, hsqa]
      rw [hsqpi2]
    have hr_mem := hsqrt_mem t ⟨ht.1.le, ht.2.le⟩
    have hpsi_d := hasDerivAt_psiHeight hr_mem.1 hr_mem.2
    exact (hpsi_d.comp t h2').add (hasDerivAt_id' t)
  have hG_anti : AntitoneOn G (Set.Icc 0 M) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 M) hG_cont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hG_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hG_deriv t ht).deriv]
      have hat_pos : 0 < a t := ha_pos t ⟨ht.1.le, ht.2⟩
      have hr_pos : 0 < Real.sqrt (a t / Real.pi) := Real.sqrt_pos.mpr (div_pos hat_pos hpi)
      have hr_lt : Real.sqrt (a t / Real.pi) < 1 := (hsqrt_mem t ⟨ht.1.le, ht.2.le⟩).2
      have hphi_pos : 0 < phiEnv (Real.sqrt (a t / Real.pi)) := phiEnv_pos hr_pos hr_lt
      have hden_pos : 0 < 2 * Real.sqrt (Real.pi * a t) := by positivity
      have hineq := (ha_ode t ht).2
      have hprod_pos : 0 < 2 * Real.sqrt (Real.pi * a t) * phiEnv (Real.sqrt (a t / Real.pi)) :=
        mul_pos hden_pos hphi_pos
      have hquot : (phiEnv (Real.sqrt (a t / Real.pi)))⁻¹ *
          (deriv a t / (2 * Real.sqrt (Real.pi * a t))) ≤ -1 := by
        rw [inv_mul_eq_div, div_div]
        rw [div_le_iff₀ hprod_pos]
        linarith
      linarith
  have hGM_le_G0 := hG_anti ⟨le_rfl, hM0.le⟩ ⟨hM0.le, le_rfl⟩ hM0.le
  have hGM : G M = M := by
    simp [G, haM, psiHeight_zero]
  have hG0 : G 0 = psiHeight R := by
    have hsimp : Real.pi * R ^ 2 / Real.pi = R ^ 2 := by field_simp [hpi.ne']
    simp [G, ha0, hsimp, Real.sqrt_sq hR0.le]
  linarith

/-! ### Part 3: Alternating Taylor Bounds for `Real.exp (-y)` -/

private noncomputable def expNegSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, y => expNegSum n y + (-y) ^ n / (n.factorial : ℝ)

private lemma expNegSum_zero_succ (n : ℕ) : expNegSum (n + 1) 0 = 1 := by
  induction n with
  | zero => simp [expNegSum]
  | succ k ih =>
    change expNegSum (k + 1) 0 + (-0) ^ (k + 1) / ((k + 1).factorial : ℝ) = 1
    rw [ih]
    simp [zero_pow (Nat.succ_ne_zero k)]

private lemma hasDerivAt_expNegSum (n : ℕ) (y : ℝ) :
    HasDerivAt (expNegSum (n + 1)) (-expNegSum n y) y := by
  induction n with
  | zero =>
    have hfun : expNegSum 1 = fun _ => (1 : ℝ) := by
      ext t; simp [expNegSum]
    rw [hfun]
    simpa [expNegSum] using hasDerivAt_const y (1 : ℝ)
  | succ k ih =>
    have hpow : HasDerivAt (fun t : ℝ => (-t) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (-y) ^ k * (-1)) y := by
      have hneg : HasDerivAt (fun t : ℝ => -t) (-1) y := (hasDerivAt_id' y).neg
      have hcomp := (hasDerivAt_pow (k + 1) (-y)).comp y hneg
      refine hcomp.congr_deriv ?_
      simp
    have hterm : HasDerivAt (fun t : ℝ => (-t) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((-y) ^ k / (k.factorial : ℝ))) y := by
      refine (hpow.div_const (((k + 1).factorial : ℝ))).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hne2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hne1, hne2]
    have hsum := ih.add hterm
    refine hsum.congr_deriv ?_
    simp [expNegSum]
    ring

private lemma exp_neg_taylor_alt (m : ℕ) :
    (∀ y : ℝ, 0 ≤ y → expNegSum (2 * m) y ≤ Real.exp (-y)) ∧
    (∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ expNegSum (2 * m + 1) y) := by
  have hderiv_err : ∀ n y, HasDerivAt (fun t => Real.exp (-t) - expNegSum (n + 1) t)
      (-(Real.exp (-y) - expNegSum n y)) y := by
    intro n y
    have hexp : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-y)) y := by
      have hcomp := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id' y).neg
      refine hcomp.congr_deriv ?_
      ring
    refine (hexp.sub (hasDerivAt_expNegSum n y)).congr_deriv ?_
    ring
  induction m with
  | zero =>
    refine ⟨fun y _ => by simp [expNegSum, (Real.exp_pos (-y)).le], fun y hy => ?_⟩
    have h1 : expNegSum 1 y = 1 := by simp [expNegSum]
    rw [h1]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ k ih =>
    have h_even : ∀ y : ℝ, 0 ≤ y → expNegSum (2 * (k + 1)) y ≤ Real.exp (-y) := by
      intro y hy
      set f : ℝ → ℝ := fun t => Real.exp (-t) - expNegSum (2 * k + 2) t
      have hf0 : f 0 = 0 := by simp [f, expNegSum_zero_succ]
      have hmono : MonotoneOn f (Set.Icc 0 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        · exact fun t _ => (hderiv_err (2 * k + 1) t).continuousAt.continuousWithinAt
        · exact fun t _ => (hderiv_err (2 * k + 1) t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hderiv_err (2 * k + 1) t).deriv]
          linarith [ih.2 t ht.1.le]
      have hle := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
      have : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [this]
      linarith [hf0]
    refine ⟨h_even, ?_⟩
    intro y hy
    set g : ℝ → ℝ := fun t => Real.exp (-t) - expNegSum (2 * k + 3) t
    have hg0 : g 0 = 0 := by simp [g, expNegSum_zero_succ]
    have hanti : AntitoneOn g (Set.Icc 0 y) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 y)
      · exact fun t _ => (hderiv_err (2 * k + 2) t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderiv_err (2 * k + 2) t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv_err (2 * k + 2) t).deriv]
        have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
        have he := h_even t ht.1.le
        rw [h2] at he
        linarith
    have hle := hanti ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
    have : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    rw [this]
    linarith [hg0]

/-! ### Part 4: `Rmax` Properties and 11-Digit Certified Rational Bounds -/

lemma uStar_bounds :
    (3090169943749 : ℝ) / 5000000000000 < uStar ∧
    uStar < (6180339887499 : ℝ) / 10000000000000 := by
  unfold uStar
  have h5_lo : (2 * ((3090169943749 : ℝ) / 5000000000000) + 1) < Real.sqrt 5 := by
    have hsq : (2 * ((3090169943749 : ℝ) / 5000000000000) + 1) ^ 2 < 5 := by norm_num
    have := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by norm_num)] at this
  have h5_hi : Real.sqrt 5 < 2 * ((6180339887499 : ℝ) / 10000000000000) + 1 := by
    have hsq : (5 : ℝ) < (2 * ((6180339887499 : ℝ) / 10000000000000) + 1) ^ 2 := by norm_num
    have := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num)] at this
  constructor <;> linarith

lemma sqrt_uStar_bounds :
    (7861513777573 : ℝ) / 10000000000000 < Real.sqrt uStar ∧
    Real.sqrt uStar < (314460551103 : ℝ) / 400000000000 := by
  have ⟨hu_lo, hu_hi⟩ := uStar_bounds
  constructor
  · have hsq : ((7861513777573 : ℝ) / 10000000000000) ^ 2 < uStar := by
      have : ((7861513777573 : ℝ) / 10000000000000) ^ 2 <
          (3090169943749 : ℝ) / 5000000000000 := by norm_num
      linarith
    have := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by norm_num)] at this
  · have hsq : uStar < ((314460551103 : ℝ) / 400000000000) ^ 2 := by
      have : (6180339887499 : ℝ) / 10000000000000 <
          ((314460551103 : ℝ) / 400000000000) ^ 2 := by norm_num
      linarith
    have := Real.sqrt_lt_sqrt uStar_pos.le hsq
    rwa [Real.sqrt_sq (by norm_num)] at this

lemma Rmax_gt_uStar : uStar < Rmax := by
  unfold Rmax
  have ⟨hsu_lo, _⟩ := sqrt_uStar_bounds
  have hE_pos : 0 < (Real.sqrt uStar - (1 / 2 : ℝ)) / uStar ^ ((5 : ℝ) / 2) := by
    have hnum : 0 < Real.sqrt uStar - (1 / 2 : ℝ) := by linarith
    have hden : 0 < uStar ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos uStar_pos _
    exact div_pos hnum hden
  have hexp_lt : Real.exp (-((Real.sqrt uStar - (1 / 2 : ℝ)) / uStar ^ ((5 : ℝ) / 2))) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hu2_pos : 0 < uStar ^ 2 := pow_pos uStar_pos 2
  have hmul : uStar ^ 2 * Real.exp (-((Real.sqrt uStar - (1 / 2 : ℝ)) / uStar ^ ((5 : ℝ) / 2))) <
      uStar ^ 2 := by nlinarith
  linarith [one_sub_uStar]

lemma Rmax_lt_one : Rmax < 1 := by
  unfold Rmax
  have hu2_pos : 0 < uStar ^ 2 := pow_pos uStar_pos 2
  have hexp_pos : 0 < Real.exp (-((Real.sqrt uStar - (1 / 2 : ℝ)) / uStar ^ ((5 : ℝ) / 2))) :=
    Real.exp_pos _
  nlinarith

lemma Rmax_pos : 0 < Rmax := lt_trans uStar_pos Rmax_gt_uStar

lemma psiHeight_Rmax : psiHeight Rmax = (1 / 2 : ℝ) := by
  simp only [psiHeight, not_le.mpr Rmax_gt_uStar, ↓reduceIte]
  unfold Rmax
  set E := (Real.sqrt uStar - (1 / 2 : ℝ)) / uStar ^ ((5 : ℝ) / 2)
  have hsub : 1 - (1 - uStar ^ 2 * Real.exp (-E)) = uStar ^ 2 * Real.exp (-E) := by ring
  rw [hsub]
  have hu : uStar ≠ 0 := uStar_pos.ne'
  have hdiv : uStar ^ 2 / (uStar ^ 2 * Real.exp (-E)) = Real.exp E := by
    rw [Real.exp_neg]
    field_simp [hu, (Real.exp_pos E).ne']
  rw [hdiv, Real.log_exp]
  have hden : uStar ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos uStar_pos _).ne'
  dsimp [E]
  field_simp [hden]
  ring

lemma Rmax_tight_bounds :
    (10658894247 : ℝ) / 12500000000 < Rmax ∧
    Rmax < (85271153977 : ℝ) / 100000000000 := by
  have ⟨hu_lo, hu_hi⟩ := uStar_bounds
  have ⟨hsu_lo, hsu_hi⟩ := sqrt_uStar_bounds
  set E := (Real.sqrt uStar - (1 / 2 : ℝ)) / uStar ^ ((5 : ℝ) / 2)
  have hden_eq : uStar ^ ((5 : ℝ) / 2) = uStar ^ 2 * Real.sqrt uStar := uStar_rpow_five_halves
  have hE_lo : (1905877300713 : ℝ) / 2000000000000 < E := by
    dsimp [E]
    rw [hden_eq, lt_div_iff₀ (by positivity)]
    have hden_ub : uStar ^ 2 * Real.sqrt uStar <
        ((6180339887499 : ℝ) / 10000000000000) ^ 2 * ((314460551103 : ℝ) / 400000000000) := by
      have hsq : uStar ^ 2 < ((6180339887499 : ℝ) / 10000000000000) ^ 2 := by nlinarith [uStar_pos]
      exact mul_lt_mul'' hsq hsu_hi (sq_nonneg uStar) (Real.sqrt_nonneg _)
    have hnum_cmp : ((1905877300713 : ℝ) / 2000000000000) *
        (((6180339887499 : ℝ) / 10000000000000) ^ 2 * ((314460551103 : ℝ) / 400000000000)) <
        (7861513777573 : ℝ) / 10000000000000 - 1 / 2 := by norm_num
    nlinarith
  have hE_hi : E < (9529386503579 : ℝ) / 10000000000000 := by
    dsimp [E]
    rw [hden_eq, div_lt_iff₀ (by positivity)]
    have hden_lb : ((3090169943749 : ℝ) / 5000000000000) ^ 2 *
        ((7861513777573 : ℝ) / 10000000000000) < uStar ^ 2 * Real.sqrt uStar := by
      have hsq : ((3090169943749 : ℝ) / 5000000000000) ^ 2 < uStar ^ 2 := by nlinarith [uStar_pos]
      exact mul_lt_mul'' hsq hsu_lo (by positivity) (by positivity)
    have hnum_cmp : (314460551103 : ℝ) / 400000000000 - 1 / 2 <
        ((9529386503579 : ℝ) / 10000000000000) *
        (((3090169943749 : ℝ) / 5000000000000) ^ 2 * ((7861513777573 : ℝ) / 10000000000000)) := by
      norm_num
    nlinarith
  -- Bound exp(-E) via exp(-x) = (exp(-x/8))^8 and alternating Taylor order 10/11
  have hexp_pow8 : ∀ x : ℝ, Real.exp (-x) = (Real.exp (-(x / 8))) ^ 8 := by
    intro x
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hexp_lo : ((443851819617 : ℝ) / 500000000000) ^ 8 < Real.exp (-E) := by
    have h1 : Real.exp (-((9529386503579 : ℝ) / 10000000000000)) < Real.exp (-E) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [hexp_pow8] at h1
    have ht := (exp_neg_taylor_alt 5).1 (((9529386503579 : ℝ) / 10000000000000) / 8) (by norm_num)
    have hnum : (443851819617 : ℝ) / 500000000000 <
        expNegSum 10 (((9529386503579 : ℝ) / 10000000000000) / 8) := by
      norm_num [expNegSum, Nat.factorial]
    have hbase : (443851819617 : ℝ) / 500000000000 <
        Real.exp (-(((9529386503579 : ℝ) / 10000000000000) / 8)) := lt_of_lt_of_le hnum ht
    have hpow := pow_lt_pow_left₀ hbase (by norm_num) (by norm_num : 8 ≠ 0)
    exact lt_trans hpow h1
  have hexp_hi : Real.exp (-E) < ((4438518196171 : ℝ) / 5000000000000) ^ 8 := by
    have h1 : Real.exp (-E) < Real.exp (-(((1905877300713 : ℝ) / 2000000000000) / 8)) ^ 8 := by
      rw [← hexp_pow8]
      exact Real.exp_lt_exp.mpr (by linarith)
    have ht := (exp_neg_taylor_alt 5).2 (((1905877300713 : ℝ) / 2000000000000) / 8) (by norm_num)
    have hnum : expNegSum 11 (((1905877300713 : ℝ) / 2000000000000) / 8) <
        (4438518196171 : ℝ) / 5000000000000 := by
      norm_num [expNegSum, Nat.factorial]
    have hbase : Real.exp (-(((1905877300713 : ℝ) / 2000000000000) / 8)) <
        (4438518196171 : ℝ) / 5000000000000 := lt_of_le_of_lt ht hnum
    have hpow := pow_lt_pow_left₀ hbase (Real.exp_pos _).le (by norm_num : 8 ≠ 0)
    exact lt_trans h1 hpow
  unfold Rmax
  constructor
  · have hprod : uStar ^ 2 * Real.exp (-E) <
        ((6180339887499 : ℝ) / 10000000000000) ^ 2 *
          ((4438518196171 : ℝ) / 5000000000000) ^ 8 := by
      have hsq : uStar ^ 2 < ((6180339887499 : ℝ) / 10000000000000) ^ 2 := by nlinarith [uStar_pos]
      exact mul_lt_mul'' hsq hexp_hi (sq_nonneg uStar) (Real.exp_pos _).le
    have hnum : (10658894247 : ℝ) / 12500000000 <
        1 - ((6180339887499 : ℝ) / 10000000000000) ^ 2 *
          ((4438518196171 : ℝ) / 5000000000000) ^ 8 := by norm_num
    linarith
  · have hprod : ((3090169943749 : ℝ) / 5000000000000) ^ 2 *
        ((443851819617 : ℝ) / 500000000000) ^ 8 < uStar ^ 2 * Real.exp (-E) := by
      have hsq : ((3090169943749 : ℝ) / 5000000000000) ^ 2 < uStar ^ 2 := by nlinarith [uStar_pos]
      exact mul_lt_mul'' hsq hexp_lo (by positivity) (by positivity)
    have hnum : 1 - ((3090169943749 : ℝ) / 5000000000000) ^ 2 *
        ((443851819617 : ℝ) / 500000000000) ^ 8 < (85271153977 : ℝ) / 100000000000 := by norm_num
    linarith

/-! ### Part 5: Main Theorems (`C13`, `C14`, `C20`) -/

/-- Theorem 1.3, Steps 3--4 (`C13`): Coarea ODE height bound and 8-digit `R_max` certificate. -/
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
  have ⟨hRm_lo, hRm_hi⟩ := Rmax_tight_bounds
  refine ⟨fun R hR => integral_phiEnv_inv_eq_psiHeight hR.1 hR.2,
    fun R M a hR0 hR1 hM0 hc ha h0 hM hp hode =>
      coarea_ode_height_bound hR0 hR1 hM0 hc ha h0 hM hp hode,
    strictMonoOn_psiHeight,
    ⟨Rmax_pos, Rmax_lt_one, psiHeight_Rmax⟩,
    ?_,
    ⟨by linarith, by linarith⟩,
    ⟨?_, ?_⟩⟩
  · intro R hR hEq
    exact strictMonoOn_psiHeight.injOn hR ⟨Rmax_pos, Rmax_lt_one⟩ (hEq.trans psiHeight_Rmax.symm)
  · have hsq : ((10658894247 : ℝ) / 12500000000) ^ 2 < Rmax ^ 2 := by nlinarith [Rmax_pos]
    have hnum : (72711697 : ℝ) / 100000000 < ((10658894247 : ℝ) / 12500000000) ^ 2 := by norm_num
    linarith
  · have hsq : Rmax ^ 2 < ((85271153977 : ℝ) / 100000000000) ^ 2 := by nlinarith [Rmax_pos]
    have hnum : ((85271153977 : ℝ) / 100000000000) ^ 2 < (72711698 : ℝ) / 100000000 := by norm_num
    linarith

/-- Theorem 1.3(2) (`C14`): Improved convex area existence threshold given the coarea-continuity
bridge. -/
theorem thm_1_3_golden_existence (Ω : Set (ℝ × ℝ)) (areaΩ : ℝ)
    (hpos : 0 < areaΩ) (hlt : areaΩ < Rmax ^ 2 * Real.pi)
    (hBridge : GoldenExistenceBridgeProp Ω areaΩ) :
    HasClassicalCMC1 Ω := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hRmax2_lt : Rmax ^ 2 < 1 := by nlinarith [Rmax_pos, Rmax_lt_one]
  have hlt_pi : areaΩ < Real.pi := by nlinarith
  have hdiv_lt : areaΩ / Real.pi < Rmax ^ 2 := (div_lt_iff₀ hpi).mpr hlt
  have hsqrt_lt : Real.sqrt (areaΩ / Real.pi) < Rmax := by
    have := Real.sqrt_lt_sqrt (div_nonneg hpos.le hpi.le) hdiv_lt
    rwa [Real.sqrt_sq Rmax_pos.le] at this
  have hsqrt_pos : 0 < Real.sqrt (areaΩ / Real.pi) := Real.sqrt_pos.mpr (div_pos hpos hpi)
  have hpsi_lt : psiHeight (Real.sqrt (areaΩ / Real.pi)) < (1 / 2 : ℝ) := by
    rw [← psiHeight_Rmax]
    exact strictMonoOn_psiHeight ⟨hsqrt_pos, lt_trans hsqrt_lt Rmax_lt_one⟩
      ⟨Rmax_pos, Rmax_lt_one⟩ hsqrt_lt
  exact hBridge hpos hlt_pi hpsi_lt

/-- Section 1 (`C20`): Strict threshold chain `(3) ⇒ (2) ⇒ (1)` and Bieberbach diameter corollary. -/
theorem sec_1_isoperimetric_chain :
    (∀ (A L D H : ℝ), 0 ≤ A → 0 ≤ L → 0 ≤ D → H ≠ 0 →
      L ≤ Real.pi * D → 4 * Real.pi * A ≤ L ^ 2 →
      (D * |H| < 2 → L * |H| < 2 * Real.pi) ∧
      (L * |H| < 2 * Real.pi → A * H ^ 2 < Real.pi) ∧
      (D * |H| < Real.sqrt 3 → L * |H| < Real.sqrt 3 * Real.pi)) ∧
    (∀ (A D H : ℝ), 0 ≤ A → 0 ≤ D → H ≠ 0 → 4 * A ≤ Real.pi * D ^ 2 →
      D * |H| < 2 * Rmax → A * H ^ 2 < Rmax ^ 2 * Real.pi) ∧
    ((170542307 : ℝ) / 100000000 < 2 * Rmax ∧ 2 * Rmax < (170542308 : ℝ) / 100000000) := by
  have ⟨hRm_lo, hRm_hi⟩ := Rmax_tight_bounds
  exact ⟨sec_1_isoperimetric_chain_alg.1, sec_1_isoperimetric_chain_alg.2,
    by linarith, by linarith⟩

end LopezCMC.Proofs
