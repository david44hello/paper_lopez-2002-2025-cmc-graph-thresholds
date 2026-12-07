module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.NearDisk
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

/-!
# Track A.3: Fourier Bessel Decay, Exact Positive-Kernel Identity (`C06`), & Fourier Cancellation (`C08`)

Unconditional proofs of:
- `thm_1_2_positive_kernel_proved` (`C06`, Theorem 1.2(1), `eq:pos-kernel`):
  for every `2π`-periodic `f ∈ C²(ℝ)` with mean zero and a nonzero mode `m ≥ 2`,
  `δ_crit(f) = (1/(4π²)) ∫₀^{2π} ∫₀^{2π} (π - τ) sin τ · w(θ) w(θ - τ) dτ dθ > 0`.
- `thm_1_2_fourier_cancel_proved` (`C08`, `eq:fourier-cancel`):
  exact cancellation of the `(m² - 2)` and `m = 1` Fourier modes against `(1/(2π)) ‖𝒟_L f‖_{L²}²`.
- `deltaCrit_cos_two`: exact ellipse constant `δ_crit(cos 2θ) = 15/8` (used in `C02`).
- Reusable Fourier/DtN lemmas (`dtnOp_continuous`, `dtnOp_periodic`, etc.)
  used by `EllipseCore.lean`, `PoissonCore.lean`, and `NearDiskBridges.lean`.
-/

namespace LopezCMC.Proofs

open LopezCMC

private lemma cont_int {h : ℝ → ℝ} (hh : Continuous h) :
    IntervalIntegrable h MeasureTheory.volume 0 (2 * Real.pi) :=
  hh.intervalIntegrable 0 (2 * Real.pi)

lemma intervalIntegral_tsum_of_bound {term : ℕ → ℝ → ℝ} {B : ℕ → ℝ}
    (hcont : ∀ m, Continuous (term m))
    (hB_nn : ∀ m, 0 ≤ B m)
    (hB_sum : Summable B)
    (hbound : ∀ m x, x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → |term m x| ≤ B m) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∑' m : ℕ, term m x =
      ∑' m : ℕ, ∫ x in (0 : ℝ)..(2 * Real.pi), term m x := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [intervalIntegral.integral_of_le hle]
  simp_rw [intervalIntegral.integral_of_le hle]
  rw [MeasureTheory.integral_tsum (f := term)]
  · intro m; exact (hcont m).aestronglyMeasurable
  · have hbound_enn : ∀ m : ℕ,
        ∫⁻ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖term m x‖ₑ ≤ ENNReal.ofReal ((2 * Real.pi) * B m) := by
      intro m
      calc ∫⁻ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖term m x‖ₑ
          ≤ ∫⁻ _x in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (B m) := by
            refine MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
            rw [← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hbound m x ⟨le_of_lt hx.1, hx.2⟩)
        _ = ENNReal.ofReal ((2 * Real.pi) * B m) := by
            rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
              ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have htsum_le :
        (∑' m : ℕ, ∫⁻ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖term m x‖ₑ) ≤
        ∑' m : ℕ, ENNReal.ofReal ((2 * Real.pi) * B m) :=
      ENNReal.tsum_le_tsum hbound_enn
    refine ne_of_lt (lt_of_le_of_lt htsum_le ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg hle (hB_nn m)) (hB_sum.mul_left (2 * Real.pi))]
    exact ENNReal.ofReal_lt_top

/-! ### Elementary Trigonometric Orthogonality on `[0, 2π]` -/

lemma integral_cos_nat_mul (m : ℕ) (hm : 1 ≤ m) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => Real.sin ((m : ℝ) * x) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => (m : ℝ) * x) (m : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin ((m : ℝ) * x)) (Real.cos ((m : ℝ) * θ) * (m : ℝ)) θ :=
      (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ h1
    convert h2.div_const (m : ℝ) using 1
    field_simp [hm0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cont_int (by fun_prop))]
  have hsin2 : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * m)
  simp [hsin2]

lemma integral_sin_nat_mul (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * θ) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => -Real.cos ((m : ℝ) * x) / (m : ℝ)) (Real.sin ((m : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => (m : ℝ) * x) (m : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.cos ((m : ℝ) * x)) (-Real.sin ((m : ℝ) * θ) * (m : ℝ)) θ :=
      (Real.hasDerivAt_cos ((m : ℝ) * θ)).comp θ h1
    convert h2.neg.div_const (m : ℝ) using 1
    field_simp [hm0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cont_int (by fun_prop))]
  have hcos2 : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by
    rw [show (m : ℝ) * (2 * Real.pi) = ((m : ℕ) : ℝ) * (2 * Real.pi) by ring]
    simpa [mul_comm] using Real.cos_nat_mul_two_pi m
  simp [hcos2]

lemma integral_cos_mul_cos (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      if m = n then Real.pi else 0 := by
  have hprod : (fun θ : ℝ => Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) =
      fun θ => (1 / 2 : ℝ) * (Real.cos (((m + n : ℕ) : ℝ) * θ) +
        Real.cos (((m : ℝ) - (n : ℝ)) * θ)) := by
    funext θ
    have h1 := Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h2 := Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h3 : ((m + n : ℕ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
    have h4 : ((m : ℝ) - (n : ℝ)) * θ = (m : ℝ) * θ - (n : ℝ) * θ := by ring
    rw [h3, h4, h1, h2]; ring
  rw [hprod, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
      integral_cos_nat_mul (m + n) (by omega), zero_add]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    ring
  · have hdiff : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((m : ℝ) - (n : ℝ)) * θ) = 0 := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hsub : (fun θ : ℝ => Real.cos (((m : ℝ) - (n : ℝ)) * θ)) =
            fun θ => Real.cos (((n - m : ℕ) : ℝ) * θ) := by
          funext θ
          rw [show ((n - m : ℕ) : ℝ) * θ = -(((m : ℝ) - (n : ℝ)) * θ) by
            rw [Nat.cast_sub (le_of_lt hlt)]; ring, Real.cos_neg]
        rw [hsub]; exact integral_cos_nat_mul (n - m) (by omega)
      · have hsub : (fun θ : ℝ => Real.cos (((m : ℝ) - (n : ℝ)) * θ)) =
            fun θ => Real.cos (((m - n : ℕ) : ℝ) * θ) := by
          funext θ; rw [Nat.cast_sub (le_of_lt hgt)]
        rw [hsub]; exact integral_cos_nat_mul (m - n) (by omega)
    rw [hdiff, mul_zero]

lemma integral_sin_mul_sin (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      if m = n then Real.pi else 0 := by
  have hprod : (fun θ : ℝ => Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) =
      fun θ => (1 / 2 : ℝ) * (Real.cos (((m : ℝ) - (n : ℝ)) * θ) -
        Real.cos (((m + n : ℕ) : ℝ) * θ)) := by
    funext θ
    have h1 := Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h2 := Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h3 : ((m + n : ℕ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
    have h4 : ((m : ℝ) - (n : ℝ)) * θ = (m : ℝ) * θ - (n : ℝ) * θ := by ring
    rw [h3, h4, h1, h2]; ring
  rw [hprod, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (cont_int (by fun_prop)) (cont_int (by fun_prop)),
      integral_cos_nat_mul (m + n) (by omega), sub_zero]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    ring
  · have hdiff : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((m : ℝ) - (n : ℝ)) * θ) = 0 := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hsub : (fun θ : ℝ => Real.cos (((m : ℝ) - (n : ℝ)) * θ)) =
            fun θ => Real.cos (((n - m : ℕ) : ℝ) * θ) := by
          funext θ
          rw [show ((n - m : ℕ) : ℝ) * θ = -(((m : ℝ) - (n : ℝ)) * θ) by
            rw [Nat.cast_sub (le_of_lt hlt)]; ring, Real.cos_neg]
        rw [hsub]; exact integral_cos_nat_mul (n - m) (by omega)
      · have hsub : (fun θ : ℝ => Real.cos (((m : ℝ) - (n : ℝ)) * θ)) =
            fun θ => Real.cos (((m - n : ℕ) : ℝ) * θ) := by
          funext θ; rw [Nat.cast_sub (le_of_lt hgt)]
        rw [hsub]; exact integral_cos_nat_mul (m - n) (by omega)
    rw [hdiff, mul_zero]

lemma integral_cos_mul_sin (m n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) = 0 := by
  have hprod : (fun θ : ℝ => Real.cos ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) =
      fun θ => (1 / 2 : ℝ) * (Real.sin (((m + n : ℕ) : ℝ) * θ) -
        Real.sin (((m : ℝ) - (n : ℝ)) * θ)) := by
    funext θ
    have h1 := Real.sin_add ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h2 := Real.sin_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h3 : ((m + n : ℕ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
    have h4 : ((m : ℝ) - (n : ℝ)) * θ = (m : ℝ) * θ - (n : ℝ) * θ := by ring
    rw [h3, h4, h1, h2]; ring
  rw [hprod, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (cont_int (by fun_prop)) (cont_int (by fun_prop)),
      integral_sin_nat_mul (m + n), zero_sub]
  have hdiff : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (((m : ℝ) - (n : ℝ)) * θ) = 0 := by
    by_cases hmn : m = n
    · subst hmn; simp
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hsub : (fun θ : ℝ => Real.sin (((m : ℝ) - (n : ℝ)) * θ)) =
          fun θ => -Real.sin (((n - m : ℕ) : ℝ) * θ) := by
        funext θ
        rw [show ((m : ℝ) - (n : ℝ)) * θ = -(((n - m : ℕ) : ℝ) * θ) by
          rw [Nat.cast_sub (le_of_lt hlt)]; ring, Real.sin_neg]
      rw [hsub, intervalIntegral.integral_neg, integral_sin_nat_mul (n - m), neg_zero]
    · have hsub : (fun θ : ℝ => Real.sin (((m : ℝ) - (n : ℝ)) * θ)) =
          fun θ => Real.sin (((m - n : ℕ) : ℝ) * θ) := by
        funext θ; rw [Nat.cast_sub (le_of_lt hgt)]
      rw [hsub]; exact integral_sin_nat_mul (m - n)
  rw [hdiff, neg_zero, mul_zero]

/-! ### Elementary Real Bessel Inequality and `C²` Integration by Parts -/

private lemma bessel_partial_sum (g : ℝ → ℝ) (hg : Continuous g) (N : ℕ) :
    ∑ m ∈ Finset.range N, ((fourierCos g (m + 1)) ^ 2 + (fourierSin g (m + 1)) ^ 2) ≤
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ) ^ 2 := by
  let S : ℝ → ℝ := fun θ =>
    ∑ m ∈ Finset.range N,
      (fourierCos g (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
       fourierSin g (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ))
  have hS_cont : Continuous S := continuous_finsetSum _ fun m _ => by fun_prop
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ - S θ) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ => sq_nonneg _
  have hexp : (fun θ => (g θ - S θ) ^ 2) = fun θ => (g θ) ^ 2 - 2 * (g θ * S θ) + (S θ) ^ 2 := by
    funext θ; ring
  rw [hexp] at hnn
  have h_gS : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * S θ =
      Real.pi * ∑ m ∈ Finset.range N, ((fourierCos g (m + 1)) ^ 2 + (fourierSin g (m + 1)) ^ 2) := by
    have hmul : (fun θ => g θ * S θ) = fun θ =>
        ∑ m ∈ Finset.range N,
          (fourierCos g (m + 1) * (g θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) +
           fourierSin g (m + 1) * (g θ * Real.sin (((m + 1 : ℕ) : ℝ) * θ))) := by
      funext θ; simp only [S, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hmul, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hfc : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
          Real.pi * fourierCos g (m + 1) := by
        unfold fourierCos; field_simp [ne_of_gt Real.pi_pos]
      have hfs : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Real.sin (((m + 1 : ℕ) : ℝ) * θ) =
          Real.pi * fourierSin g (m + 1) := by
        unfold fourierSin; field_simp [ne_of_gt Real.pi_pos]
      rw [hfc, hfs]; ring
    · intro m _; exact cont_int (by fun_prop)
  have h_SS : ∫ θ in (0 : ℝ)..(2 * Real.pi), (S θ) ^ 2 =
      Real.pi * ∑ m ∈ Finset.range N, ((fourierCos g (m + 1)) ^ 2 + (fourierSin g (m + 1)) ^ 2) := by
    have hsq : (fun θ => (S θ) ^ 2) = fun θ =>
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (fourierCos g (m + 1) * fourierCos g (n + 1) *
              (Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) +
           fourierCos g (m + 1) * fourierSin g (n + 1) *
              (Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) +
           fourierSin g (m + 1) * fourierCos g (n + 1) *
              (Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) +
           fourierSin g (m + 1) * fourierSin g (n + 1) *
              (Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ))) := by
      funext θ
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsq, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [intervalIntegral.integral_finsetSum]
      · have hinner : ∀ n ∈ Finset.range N,
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (fourierCos g (m + 1) * fourierCos g (n + 1) *
                  (Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) +
               fourierCos g (m + 1) * fourierSin g (n + 1) *
                  (Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) +
               fourierSin g (m + 1) * fourierCos g (n + 1) *
                  (Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) +
               fourierSin g (m + 1) * fourierSin g (n + 1) *
                  (Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)))) =
            if m = n then Real.pi * ((fourierCos g (m + 1)) ^ 2 + (fourierSin g (m + 1)) ^ 2) else 0 := by
          intro n _
          rw [intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
              intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
              intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              integral_cos_mul_cos (m + 1) (n + 1) (by omega) (by omega),
              integral_cos_mul_sin (m + 1) (n + 1),
              integral_cos_mul_sin (n + 1) (m + 1),
              integral_sin_mul_sin (m + 1) (n + 1) (by omega) (by omega)]
          by_cases hmn : m = n
          · subst hmn; simp; ring
          · simp [hmn]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq (Finset.range N) m]
        simp [hm]
      · intro n _; exact cont_int (by fun_prop)
    · intro m _
      exact cont_int (continuous_finsetSum _ fun n _ => by fun_prop)
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), ((g θ) ^ 2 - 2 * (g θ * S θ) + (S θ) ^ 2) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ) ^ 2) -
      2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * S θ) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (S θ) ^ 2) := by
    rw [intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
        intervalIntegral.integral_sub (cont_int (by fun_prop)) (cont_int (by fun_prop)),
        intervalIntegral.integral_const_mul]
  rw [hsplit, h_gS, h_SS] at hnn
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpi, mul_comm]
  linarith

private lemma periodic_deriv {f : ℝ → ℝ} (hf_per : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := by
  intro x
  have h : (fun t => f (t + 2 * Real.pi)) = f := funext hf_per
  have hd : deriv (fun t => f (t + 2 * Real.pi)) x = deriv f (x + 2 * Real.pi) :=
    deriv_comp_add_const f (2 * Real.pi) x
  rw [h] at hd
  exact hd.symm

private lemma fourierCos_ibp {f : ℝ → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    (m : ℕ) (hm : 1 ≤ m) :
    fourierCos f m = -(1 / (m : ℝ)) * fourierSin (deriv f) m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_diff : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt f (deriv f x) x :=
    fun x _ => (hf_c1.differentiable (by norm_num) x).hasDerivAt
  have hv_diff : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun θ => Real.sin ((m : ℝ) * θ) / (m : ℝ)) (Real.cos ((m : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun θ : ℝ => (m : ℝ) * θ) (m : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (m : ℝ)
    have h2 : HasDerivAt (fun θ : ℝ => Real.sin ((m : ℝ) * θ)) (Real.cos ((m : ℝ) * x) * (m : ℝ)) x :=
      (Real.hasDerivAt_sin ((m : ℝ) * x)).comp x h1
    convert h2.div_const (m : ℝ) using 1
    field_simp [hm0]
  have hf'_cont : Continuous (deriv f) := hf_c1.continuous_deriv (by norm_num)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_diff hv_diff
    (cont_int hf'_cont) (cont_int (by fun_prop))
  have hsin2 : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * m)
  simp only [hsin2, mul_zero, Real.sin_zero, zero_div, sub_self, zero_sub] at hibp
  unfold fourierCos fourierSin
  rw [hibp]
  have hpull : (fun x => deriv f x * (Real.sin ((m : ℝ) * x) / (m : ℝ))) =
      fun x => (1 / (m : ℝ)) * (deriv f x * Real.sin ((m : ℝ) * x)) := by
    funext x; ring
  rw [hpull, intervalIntegral.integral_const_mul]
  ring

private lemma fourierSin_ibp {f : ℝ → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (m : ℕ) (hm : 1 ≤ m) :
    fourierSin f m = (1 / (m : ℝ)) * fourierCos (deriv f) m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_diff : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt f (deriv f x) x :=
    fun x _ => (hf_c1.differentiable (by norm_num) x).hasDerivAt
  have hv_diff : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun θ => -Real.cos ((m : ℝ) * θ) / (m : ℝ)) (Real.sin ((m : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun θ : ℝ => (m : ℝ) * θ) (m : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (m : ℝ)
    have h2 : HasDerivAt (fun θ : ℝ => Real.cos ((m : ℝ) * θ)) (-Real.sin ((m : ℝ) * x) * (m : ℝ)) x :=
      (Real.hasDerivAt_cos ((m : ℝ) * x)).comp x h1
    convert h2.neg.div_const (m : ℝ) using 1
    field_simp [hm0]
  have hf'_cont : Continuous (deriv f) := hf_c1.continuous_deriv (by norm_num)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_diff hv_diff
    (cont_int hf'_cont) (cont_int (by fun_prop))
  have hcos2 : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by
    rw [show (m : ℝ) * (2 * Real.pi) = ((m : ℕ) : ℝ) * (2 * Real.pi) by ring]
    simpa [mul_comm] using Real.cos_nat_mul_two_pi m
  have hf2 : f (2 * Real.pi) = f 0 := by simpa [zero_add] using hf_per 0
  rw [hcos2, hf2] at hibp
  simp only [mul_zero, Real.cos_zero, sub_self, zero_sub] at hibp
  unfold fourierSin fourierCos
  rw [hibp]
  have hpull : (fun x => deriv f x * (-Real.cos ((m : ℝ) * x) / (m : ℝ))) =
      fun x => -(1 / (m : ℝ)) * (deriv f x * Real.cos ((m : ℝ) * x)) := by
    funext x; ring
  rw [hpull, intervalIntegral.integral_const_mul]
  ring

lemma fourier_c2_summable_weighted {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    Summable (fun m : ℕ =>
      (((m + 1 : ℕ) : ℝ) ^ 4) * ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2)) := by
  have hf_c1 : ContDiff ℝ 1 f := hf_c2.of_le (by norm_num)
  have hf'_c1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf_c2 |>.2.2
  have hf'_per : Function.Periodic (deriv f) (2 * Real.pi) := periodic_deriv hf_per
  have hf''_cont : Continuous (deriv (deriv f)) := hf'_c1.continuous_deriv (by norm_num)
  have heq : ∀ m : ℕ,
      (((m + 1 : ℕ) : ℝ) ^ 4) * ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2) =
      (fourierCos (deriv (deriv f)) (m + 1)) ^ 2 + (fourierSin (deriv (deriv f)) (m + 1)) ^ 2 := by
    intro m
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc := fourierCos_ibp hf_c1 (m + 1) (by omega)
    have hs := fourierSin_ibp hf_c1 hf_per (m + 1) (by omega)
    have hc' := fourierSin_ibp hf'_c1 hf'_per (m + 1) (by omega)
    have hs' := fourierCos_ibp hf'_c1 (m + 1) (by omega)
    rw [hc, hs, hc', hs']
    field_simp [hm0]
  simp_rw [heq]
  exact summable_of_sum_range_le
    (fun m => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun N => bessel_partial_sum (deriv (deriv f)) hf''_cont N)

lemma dtn_coeff_abs_summable {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    Summable (fun m : ℕ =>
      |((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ))| *
        (|fourierCos f (m + 1)| + |fourierSin f (m + 1)|)) := by
  have hw := fourier_c2_summable_weighted hf_c2 hf_per
  have hinv2 : Summable (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
    have hshift := (summable_nat_add_iff 1).mpr h
    simpa [one_div] using hshift
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    (fun m => ?_)
    ((hw.mul_left (1 / 2 : ℝ)).add hinv2)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hfac_nonneg : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ) := by
    apply div_nonneg
    · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    · exact le_of_lt hm_pos
  rw [abs_of_nonneg hfac_nonneg]
  have hfac_le : (((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hm_pos]; linarith
  have h1 : (((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ) *
      (|fourierCos f (m + 1)| + |fourierSin f (m + 1)|) ≤
      ((m + 1 : ℕ) : ℝ) * |fourierCos f (m + 1)| + ((m + 1 : ℕ) : ℝ) * |fourierSin f (m + 1)| := by
    have h := mul_le_mul_of_nonneg_right hfac_le
      (add_nonneg (abs_nonneg (fourierCos f (m + 1))) (abs_nonneg (fourierSin f (m + 1))))
    linarith
  have hA : ((m + 1 : ℕ) : ℝ) * |fourierCos f (m + 1)| ≤
      (1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 4 * (fourierCos f (m + 1)) ^ 2) +
      (1 / 2 : ℝ) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    have hsq : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * |fourierCos f (m + 1)| -
        1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    have hsq' : (((m + 1 : ℕ) : ℝ) ^ 2 * |fourierCos f (m + 1)| -
        1 / ((m + 1 : ℕ) : ℝ)) ^ 2 =
        ((m + 1 : ℕ) : ℝ) ^ 4 * (fourierCos f (m + 1)) ^ 2 -
        2 * (((m + 1 : ℕ) : ℝ) * |fourierCos f (m + 1)|) +
        1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm_pos
      have habs : |fourierCos f (m + 1)| ^ 2 = (fourierCos f (m + 1)) ^ 2 := sq_abs _
      field_simp [hm0]; linear_combination ((m + 1 : ℕ) : ℝ) ^ 6 * habs
    linarith
  have hB : ((m + 1 : ℕ) : ℝ) * |fourierSin f (m + 1)| ≤
      (1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 4 * (fourierSin f (m + 1)) ^ 2) +
      (1 / 2 : ℝ) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    have hsq : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * |fourierSin f (m + 1)| -
        1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    have hsq' : (((m + 1 : ℕ) : ℝ) ^ 2 * |fourierSin f (m + 1)| -
        1 / ((m + 1 : ℕ) : ℝ)) ^ 2 =
        ((m + 1 : ℕ) : ℝ) ^ 4 * (fourierSin f (m + 1)) ^ 2 -
        2 * (((m + 1 : ℕ) : ℝ) * |fourierSin f (m + 1)|) +
        1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm_pos
      have habs : |fourierSin f (m + 1)| ^ 2 = (fourierSin f (m + 1)) ^ 2 := sq_abs _
      field_simp [hm0]; linear_combination ((m + 1 : ℕ) : ℝ) ^ 6 * habs
    linarith
  linarith

private lemma dtn_term_bound (f : ℝ → ℝ) (m : ℕ) (θ : ℝ) :
    ‖((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
      (fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
       fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ))‖ ≤
    |((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ))| *
      (|fourierCos f (m + 1)| + |fourierSin f (m + 1)|) := by
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
          fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ)|
      ≤ |fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)| +
        |fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ)| := abs_add_le _ _
    _ = |fourierCos f (m + 1)| * |Real.cos (((m + 1 : ℕ) : ℝ) * θ)| +
        |fourierSin f (m + 1)| * |Real.sin (((m + 1 : ℕ) : ℝ) * θ)| := by rw [abs_mul, abs_mul]
    _ ≤ |fourierCos f (m + 1)| * 1 + |fourierSin f (m + 1)| * 1 :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    _ = |fourierCos f (m + 1)| + |fourierSin f (m + 1)| := by ring

lemma dtnOp_continuous {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) : Continuous (dtnOp f) := by
  refine continuous_tsum
    (fun m => by fun_prop)
    (dtn_coeff_abs_summable hf_c2 hf_per)
    (fun m θ => dtn_term_bound f m θ)

lemma dtnOp_periodic (f : ℝ → ℝ) : Function.Periodic (dtnOp f) (2 * Real.pi) := by
  intro θ
  unfold dtnOp
  congr 1; funext m
  have hmul : ((m + 1 : ℕ) : ℝ) * (θ + 2 * Real.pi) =
      ((m + 1 : ℕ) : ℝ) * θ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
  rw [hmul, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-! ### Term-by-Term Integration Against Bounded Continuous Weight `g` -/

private lemma integral_mul_dtnOp {f g : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * dtnOp f θ =
      ∑' m : ℕ,
        ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
          (fourierCos f (m + 1) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) +
           fourierSin f (m + 1) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Real.sin (((m + 1 : ℕ) : ℝ) * θ))) := by
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |g θ| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun θ hθ => le_trans (by simpa [Real.norm_eq_abs] using hM θ hθ) (le_max_left _ _)⟩
  obtain ⟨M, hM0, hMg⟩ := hM
  let term : ℕ → ℝ → ℝ := fun m θ =>
    g θ * (((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
      (fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
       fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ)))
  have hterm_eq : (fun θ => g θ * dtnOp f θ) = fun θ => ∑' m : ℕ, term m θ := by
    funext θ; unfold dtnOp; rw [tsum_mul_left]
  rw [hterm_eq]
  have h_int_sum :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' m : ℕ, term m θ =
      ∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), term m θ := by
    refine intervalIntegral_tsum_of_bound
      (B := fun m => M * (|((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ))| *
        (|fourierCos f (m + 1)| + |fourierSin f (m + 1)|)))
      (fun m => by dsimp only [term]; fun_prop)
      (fun m => by positivity)
      ((dtn_coeff_abs_summable hf_c2 hf_per).mul_left M)
      (fun m θ hθ => ?_)
    dsimp only [term]
    rw [abs_mul]
    exact mul_le_mul (hMg θ hθ) (by simpa only [Real.norm_eq_abs] using dtn_term_bound f m θ) (abs_nonneg _) hM0
  rw [h_int_sum]
  congr 1; funext m
  have h1 : (fun θ => term m θ) = fun θ =>
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
        (fourierCos f (m + 1) * (g θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) +
         fourierSin f (m + 1) * (g θ * Real.sin (((m + 1 : ℕ) : ℝ) * θ))) := by
    funext θ; dsimp only [term]; ring
  rw [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma integral_dtnOp_eq_zero {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), dtnOp f θ = 0 := by
  have h := integral_mul_dtnOp hf_c2 hf_per (g := fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul] at h
  rw [h]
  have hzero : ∀ m : ℕ,
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
        (fourierCos f (m + 1) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((m + 1 : ℕ) : ℝ) * θ)) +
         fourierSin f (m + 1) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (((m + 1 : ℕ) : ℝ) * θ))) = 0 := by
    intro m
    rw [integral_cos_nat_mul (m + 1) (by omega), integral_sin_nat_mul (m + 1)]
    ring
  rw [show (fun m : ℕ =>
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
        (fourierCos f (m + 1) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((m + 1 : ℕ) : ℝ) * θ)) +
         fourierSin f (m + 1) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (((m + 1 : ℕ) : ℝ) * θ)))) =
      fun _ => 0 from funext hzero, tsum_zero]

lemma integral_dtnOp_cos {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (n : ℕ) (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), dtnOp f θ * Real.cos ((n : ℝ) * θ) =
      Real.pi * ((((n : ℝ) ^ 2 - 1) / (n : ℝ)) * fourierCos f n) := by
  have hcomm : (fun θ => dtnOp f θ * Real.cos ((n : ℝ) * θ)) =
      fun θ => Real.cos ((n : ℝ) * θ) * dtnOp f θ := funext fun _ => mul_comm _ _
  rw [hcomm, integral_mul_dtnOp hf_c2 hf_per (by fun_prop : Continuous (fun θ => Real.cos ((n : ℝ) * θ)))]
  have hterm : ∀ m : ℕ,
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
        (fourierCos f (m + 1) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) +
         fourierSin f (m + 1) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) * Real.sin (((m + 1 : ℕ) : ℝ) * θ))) =
      if m = n - 1 then Real.pi * ((((n : ℝ) ^ 2 - 1) / (n : ℝ)) * fourierCos f n) else 0 := by
    intro m
    rw [integral_cos_mul_cos n (m + 1) hn (by omega), integral_cos_mul_sin n (m + 1)]
    by_cases hmn : m = n - 1
    · have hmn' : n = m + 1 := by omega
      subst hmn'
      simp only [Nat.add_sub_cancel, ↓reduceIte, mul_zero, add_zero]; ring
    · have hmn' : n ≠ m + 1 := by omega
      simp [hmn, hmn']
  simp_rw [hterm]
  exact tsum_ite_eq (n - 1) _

lemma integral_dtnOp_sin {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (n : ℕ) (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), dtnOp f θ * Real.sin ((n : ℝ) * θ) =
      Real.pi * ((((n : ℝ) ^ 2 - 1) / (n : ℝ)) * fourierSin f n) := by
  have hcomm : (fun θ => dtnOp f θ * Real.sin ((n : ℝ) * θ)) =
      fun θ => Real.sin ((n : ℝ) * θ) * dtnOp f θ := funext fun _ => mul_comm _ _
  rw [hcomm, integral_mul_dtnOp hf_c2 hf_per (by fun_prop : Continuous (fun θ => Real.sin ((n : ℝ) * θ)))]
  have hterm : ∀ m : ℕ,
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
        (fourierCos f (m + 1) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * θ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) +
         fourierSin f (m + 1) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * θ) * Real.sin (((m + 1 : ℕ) : ℝ) * θ))) =
      if m = n - 1 then Real.pi * ((((n : ℝ) ^ 2 - 1) / (n : ℝ)) * fourierSin f n) else 0 := by
    intro m
    have hcs : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * θ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) = 0 := by
      have : (fun θ => Real.sin ((n : ℝ) * θ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) =
          fun θ => Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ) := funext fun _ => mul_comm _ _
      rw [this]; exact integral_cos_mul_sin (m + 1) n
    rw [hcs, integral_sin_mul_sin n (m + 1) hn (by omega)]
    by_cases hmn : m = n - 1
    · have hmn' : n = m + 1 := by omega
      subst hmn'
      simp only [Nat.add_sub_cancel, ↓reduceIte, mul_zero, zero_add]; ring
    · have hmn' : n ≠ m + 1 := by omega
      simp [hmn, hmn']
  simp_rw [hterm]
  exact tsum_ite_eq (n - 1) _

lemma integral_dtnOp_sq {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (dtnOp f θ) ^ 2 =
      Real.pi * ∑' m : ℕ,
        ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) ^ 2 *
          ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2) := by
  have hsq : (fun θ => (dtnOp f θ) ^ 2) = fun θ => dtnOp f θ * dtnOp f θ := funext fun _ => sq _
  rw [hsq, integral_mul_dtnOp hf_c2 hf_per (dtnOp_continuous hf_c2 hf_per), ← tsum_mul_left]
  congr 1; funext m
  rw [integral_dtnOp_cos hf_c2 hf_per (m + 1) (by omega),
      integral_dtnOp_sin hf_c2 hf_per (m + 1) (by omega)]
  ring

/-! ### `C08`: Exact Fourier Cancellation (`eq:fourier-cancel`) -/

/-- `C08`: Exact Fourier cancellation of `(m² - 2)` and `m = 1` modes leaving `δ + Λ_area(f)`. -/
theorem thm_1_2_fourier_cancel_proved (f : ℝ → ℝ) (g_bar : ℝ)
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
  rw [integral_dtnOp_sq hf_c2 hf_per]
  have hw := fourier_c2_summable_weighted hf_c2 hf_per
  have hS0 : Summable (fun m : ℕ => (fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun m => add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun m => ?_) hw
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hm2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hm4 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 4 := by
      have : ((m + 1 : ℕ) : ℝ) ^ 4 = (((m + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      rw [this]; nlinarith
    nlinarith [add_nonneg (sq_nonneg (fourierCos f (m + 1))) (sq_nonneg (fourierSin f (m + 1)))]
  have hS2 : Summable (fun m : ℕ =>
      (((m + 1 : ℕ) : ℝ) ^ 2) * ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2)) := by
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (fun m => ?_) hw
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hm2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hle : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 4 := by
      have : ((m + 1 : ℕ) : ℝ) ^ 4 = (((m + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      rw [this]; nlinarith
    exact mul_le_mul_of_nonneg_right hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hSA : Summable (fun m : ℕ =>
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 2) *
        ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2))) := by
    have heq : (fun m : ℕ => ((((m + 1 : ℕ) : ℝ) ^ 2 - 2) *
          ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2))) =
        fun m => (((m + 1 : ℕ) : ℝ) ^ 2) * ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2) -
          2 * ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2) := funext fun _ => by ring
    rw [heq]; exact hS2.sub (hS0.mul_left 2)
  have hSB : Summable (fun m : ℕ =>
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) ^ 2 *
        ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2)) := by
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (fun m => ?_) hS2
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hle : ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hsub : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ) :=
        div_nonneg (by nlinarith) (le_of_lt hpos)
      have hlt : (((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hpos]; linarith
      exact pow_le_pow_left₀ hsub hlt 2
    exact mul_le_mul_of_nonneg_right hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hSC : Summable (fun m : ℕ =>
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ) ^ 2) *
        ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2)) := by
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (div_nonneg (by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith) (sq_nonneg _))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))) (fun m => ?_) hS0
    have hpos2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hle : (((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one hpos2]; linarith
    simpa using mul_le_mul_of_nonneg_right hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hcoeff : (1 / (2 * Real.pi)) * (Real.pi * ∑' m : ℕ,
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) ^ 2 *
        ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2)) =
      (1 / 2 : ℝ) * ∑' m : ℕ,
        ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) ^ 2 *
          ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2) := by
    field_simp [hpi0]
  rw [hcoeff]
  have hlam : lambdaArea f =
      (1 / 2 : ℝ) * ∑' m : ℕ,
        ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ) ^ 2) *
          ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2) := by
    unfold lambdaArea
    congr 1
    rw [hSC.tsum_eq_zero_add]
    simp only [Nat.cast_one, one_pow, sub_self, zero_div, zero_mul, zero_add]
  rw [hlam]
  have hdiff_sum :
      (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ 2 - 2) *
        ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2))) -
      (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) ^ 2 *
        ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2)) =
      -(∑' m : ℕ, ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2)) +
      (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ) ^ 2) *
        ((fourierCos f (m + 1)) ^ 2 + (fourierSin f (m + 1)) ^ 2)) := by
    rw [← hSA.tsum_sub hSB, ← tsum_neg, ← hS0.neg.tsum_add hSC]
    congr 1; funext m
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0]; ring
  linarith

/-! ### Exact Fourier Integrals of `K(τ) = (1/(2π)) (1 - (π - τ) sin τ)` -/

private lemma integral_pi_sub_mul_sin (k : ℕ) (hk : 1 ≤ k) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), (Real.pi - τ) * Real.sin ((k : ℝ) * τ) =
      2 * Real.pi / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℝ := fun τ =>
    -((Real.pi - τ) * Real.cos ((k : ℝ) * τ)) / (k : ℝ) -
      Real.sin ((k : ℝ) * τ) / ((k : ℝ) ^ 2)
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F ((Real.pi - τ) * Real.sin ((k : ℝ) * τ)) τ := by
    intro τ _
    have hlin : HasDerivAt (fun x : ℝ => Real.pi - x) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub Real.pi
    have hkx : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) τ := by
      simpa using (hasDerivAt_id τ).const_mul (k : ℝ)
    have hcos : HasDerivAt (fun x : ℝ => Real.cos ((k : ℝ) * x)) (-Real.sin ((k : ℝ) * τ) * (k : ℝ)) τ :=
      (Real.hasDerivAt_cos ((k : ℝ) * τ)).comp τ hkx
    have hsin : HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x)) (Real.cos ((k : ℝ) * τ) * (k : ℝ)) τ :=
      (Real.hasDerivAt_sin ((k : ℝ) * τ)).comp τ hkx
    have h1 := ((hlin.mul hcos).neg).div_const (k : ℝ)
    have h2 := hsin.div_const ((k : ℝ) ^ 2)
    have htot := h1.sub h2
    convert htot using 1
    field_simp [hk0]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cont_int (by fun_prop))]
  have hcos2 : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((k : ℕ) : ℝ) * (2 * Real.pi) by ring]
    simpa [mul_comm] using Real.cos_nat_mul_two_pi k
  have hsin2 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * k)
  simp only [F, hcos2, hsin2, mul_zero, Real.cos_zero, Real.sin_zero, zero_div, sub_zero, mul_one]
  ring

private lemma integral_dtnKernelK_eq_zero :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ = 0 := by
  unfold dtnKernelK posKernel
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (cont_int (by fun_prop)) (cont_int (by fun_prop))]
  have h1 : ∫ τ in (0 : ℝ)..(2 * Real.pi), (Real.pi - τ) * Real.sin τ = 2 * Real.pi := by
    simpa using integral_pi_sub_mul_sin 1 (by omega)
  simp [h1]

private lemma integral_dtnKernelK_cos (m : ℕ) (hm : 2 ≤ m) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * Real.cos ((m : ℝ) * τ) =
      1 / ((m : ℝ) ^ 2 - 1) := by
  have hm_sub : (1 : ℕ) ≤ m - 1 := by omega
  have hprod : (fun τ : ℝ => dtnKernelK τ * Real.cos ((m : ℝ) * τ)) =
      fun τ => (1 / (2 * Real.pi)) *
        (Real.cos ((m : ℝ) * τ) -
          (1 / 2 : ℝ) * ((Real.pi - τ) * Real.sin (((m + 1 : ℕ) : ℝ) * τ) -
            (Real.pi - τ) * Real.sin (((m - 1 : ℕ) : ℝ) * τ))) := by
    funext τ
    unfold dtnKernelK posKernel
    have htrig : Real.sin τ * Real.cos ((m : ℝ) * τ) =
        (1 / 2 : ℝ) * (Real.sin (((m + 1 : ℕ) : ℝ) * τ) - Real.sin (((m - 1 : ℕ) : ℝ) * τ)) := by
      have ha : ((m + 1 : ℕ) : ℝ) * τ = (m : ℝ) * τ + τ := by push_cast; ring
      have hb : ((m - 1 : ℕ) : ℝ) * τ = (m : ℝ) * τ - τ := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
    have hrew : (1 - (Real.pi - τ) * Real.sin τ) * Real.cos ((m : ℝ) * τ) =
        Real.cos ((m : ℝ) * τ) - (Real.pi - τ) * (Real.sin τ * Real.cos ((m : ℝ) * τ)) := by ring
    calc 1 / (2 * Real.pi) * (1 - (Real.pi - τ) * Real.sin τ) * Real.cos ((m : ℝ) * τ)
        = 1 / (2 * Real.pi) * ((1 - (Real.pi - τ) * Real.sin τ) * Real.cos ((m : ℝ) * τ)) := by ring
      _ = 1 / (2 * Real.pi) * (Real.cos ((m : ℝ) * τ) - (Real.pi - τ) * (Real.sin τ * Real.cos ((m : ℝ) * τ))) := by rw [hrew]
      _ = 1 / (2 * Real.pi) * (Real.cos ((m : ℝ) * τ) -
            (1 / 2 : ℝ) * ((Real.pi - τ) * Real.sin (((m + 1 : ℕ) : ℝ) * τ) -
              (Real.pi - τ) * Real.sin (((m - 1 : ℕ) : ℝ) * τ))) := by rw [htrig]; ring
  rw [hprod, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (cont_int (by fun_prop)) (cont_int (by fun_prop)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (cont_int (by fun_prop)) (cont_int (by fun_prop)),
      integral_cos_nat_mul m (by omega),
      integral_pi_sub_mul_sin (m + 1) (by omega),
      integral_pi_sub_mul_sin (m - 1) hm_sub]
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hm_cast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  have hm_cast2 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hm_cast1, hm_cast2]
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h3 : (m : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  field_simp [hpi0, h1, h2, h3]
  ring

private lemma integral_dtnKernelK_sin (m : ℕ) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * Real.sin ((m : ℝ) * τ) = 0 := by
  have hsym := intervalIntegral.integral_comp_sub_left
    (fun τ => dtnKernelK τ * Real.sin ((m : ℝ) * τ)) (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
  simp only [sub_zero, sub_self] at hsym
  have heq : (fun τ => dtnKernelK (2 * Real.pi - τ) * Real.sin ((m : ℝ) * (2 * Real.pi - τ))) =
      fun τ => -(dtnKernelK τ * Real.sin ((m : ℝ) * τ)) := by
    funext τ
    have hK : dtnKernelK (2 * Real.pi - τ) = dtnKernelK τ := by
      unfold dtnKernelK posKernel
      have hsin : Real.sin (2 * Real.pi - τ) = -Real.sin τ := by
        rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
      rw [hsin]; ring
    have hS : Real.sin ((m : ℝ) * (2 * Real.pi - τ)) = -Real.sin ((m : ℝ) * τ) := by
      have : (m : ℝ) * (2 * Real.pi - τ) = ((m : ℕ) : ℝ) * (2 * Real.pi) - (m : ℝ) * τ := by ring
      rw [this, Real.sin_sub,
          show ((m : ℕ) : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi (2 * m),
          show ((2 * m : ℕ) : ℝ) * Real.pi = ((m : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      have hcos : Real.cos (((m : ℕ) : ℝ) * (2 * Real.pi)) = 1 := by
        simpa [mul_comm] using Real.cos_nat_mul_two_pi m
      rw [hcos]; ring
    rw [hK, hS]; ring
  rw [heq, intervalIntegral.integral_neg] at hsym
  linarith

/-! ### Convolution with `K` and Proof of `C06` (`thm_1_2_positive_kernel`) -/

private lemma integral_K_mul_dtnOp_shift {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (θ : ℝ) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * dtnOp f (θ - τ) =
      ∑' m : ℕ,
        (1 / ((m + 2 : ℕ) : ℝ)) *
          (fourierCos f (m + 2) * Real.cos (((m + 2 : ℕ) : ℝ) * θ) +
           fourierSin f (m + 2) * Real.sin (((m + 2 : ℕ) : ℝ) * θ)) := by
  have hK_cont : Continuous dtnKernelK := by unfold dtnKernelK posKernel; fun_prop
  obtain ⟨M, hM0, hMK⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |dtnKernelK τ| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_cont.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun τ hτ => le_trans (by simpa [Real.norm_eq_abs] using hM τ hτ) (le_max_left _ _)⟩
  let term : ℕ → ℝ → ℝ := fun m τ =>
    dtnKernelK τ * (((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
      (fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * (θ - τ)) +
       fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * (θ - τ))))
  have hterm_eq : (fun τ => dtnKernelK τ * dtnOp f (θ - τ)) = fun τ => ∑' m : ℕ, term m τ := by
    funext τ; unfold dtnOp; rw [tsum_mul_left]
  rw [hterm_eq]
  have h_int_sum :
      ∫ τ in (0 : ℝ)..(2 * Real.pi), ∑' m : ℕ, term m τ =
      ∑' m : ℕ, ∫ τ in (0 : ℝ)..(2 * Real.pi), term m τ := by
    refine intervalIntegral_tsum_of_bound
      (B := fun m => M * (|((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ))| *
        (|fourierCos f (m + 1)| + |fourierSin f (m + 1)|)))
      (fun m => by dsimp only [term]; fun_prop)
      (fun m => by positivity)
      ((dtn_coeff_abs_summable hf_c2 hf_per).mul_left M)
      (fun m τ hτ => ?_)
    dsimp only [term]
    rw [abs_mul]
    exact mul_le_mul (hMK τ hτ) (by simpa only [Real.norm_eq_abs] using dtn_term_bound f m (θ - τ)) (abs_nonneg _) hM0
  rw [h_int_sum]
  have hterm_val : ∀ m : ℕ,
      ∫ τ in (0 : ℝ)..(2 * Real.pi), term m τ =
        if m = 0 then 0 else
        (1 / ((m + 1 : ℕ) : ℝ)) *
          (fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
           fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      simp only [term, zero_add, Nat.cast_one, one_pow, sub_self, zero_div, zero_mul, mul_zero,
        ↓reduceIte]
      exact intervalIntegral.integral_zero
    · simp only [hm0, ↓reduceIte]
      have hsplit : (fun τ => term m τ) = fun τ =>
          ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
            ((fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
              fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) *
                (dtnKernelK τ * Real.cos (((m + 1 : ℕ) : ℝ) * τ)) +
             (fourierCos f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) -
              fourierSin f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) *
                (dtnKernelK τ * Real.sin (((m + 1 : ℕ) : ℝ) * τ))) := by
        funext τ; dsimp only [term]
        have hsub : ((m + 1 : ℕ) : ℝ) * (θ - τ) =
            ((m + 1 : ℕ) : ℝ) * θ - ((m + 1 : ℕ) : ℝ) * τ := by ring
        rw [hsub, Real.cos_sub, Real.sin_sub]; ring
      rw [hsplit, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_dtnKernelK_cos (m + 1) (by omega), integral_dtnKernelK_sin (m + 1)]
      have hsq : ((m + 1 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 1 by omega)
        nlinarith
      have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hsq, hpos]
      ring
  simp_rw [hterm_val]
  have hsumm : Summable (fun m : ℕ =>
      if m = 0 then (0 : ℝ) else
      (1 / ((m + 1 : ℕ) : ℝ)) *
        (fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
         fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ))) := by
    refine Summable.of_norm_bounded (g := fun m =>
        |((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ))| *
          (|fourierCos f (m + 1)| + |fourierSin f (m + 1)|))
      (dtn_coeff_abs_summable hf_c2 hf_per) fun m => ?_
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp only [hm0, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      have hm2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 1 by omega)
      have hfac : |1 / ((m + 1 : ℕ) : ℝ)| ≤ |((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ))| := by
        rw [abs_of_pos (by positivity), abs_of_pos (div_pos (by nlinarith) (by positivity))]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      refine mul_le_mul hfac ?_ (abs_nonneg _) (abs_nonneg _)
      calc |fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
              fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ)|
          ≤ |fourierCos f (m + 1)| * |Real.cos (((m + 1 : ℕ) : ℝ) * θ)| +
            |fourierSin f (m + 1)| * |Real.sin (((m + 1 : ℕ) : ℝ) * θ)| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |fourierCos f (m + 1)| + |fourierSin f (m + 1)| := by
              nlinarith [Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * θ),
                Real.abs_sin_le_one (((m + 1 : ℕ) : ℝ) * θ),
                abs_nonneg (fourierCos f (m + 1)), abs_nonneg (fourierSin f (m + 1))]
  rw [hsumm.tsum_eq_zero_add]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add]

private lemma double_integral_K_dtnOp {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        dtnOp f θ * (∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * dtnOp f (θ - τ)) =
      lambdaArea f := by
  simp_rw [integral_K_mul_dtnOp_shift hf_c2 hf_per]
  have hu_cont : Continuous (dtnOp f) := dtnOp_continuous hf_c2 hf_per
  obtain ⟨M, hM0, hMu⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |dtnOp f θ| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun θ hθ => le_trans (by simpa [Real.norm_eq_abs] using hM θ hθ) (le_max_left _ _)⟩
  let term : ℕ → ℝ → ℝ := fun m θ =>
    dtnOp f θ * ((1 / ((m + 2 : ℕ) : ℝ)) *
      (fourierCos f (m + 2) * Real.cos (((m + 2 : ℕ) : ℝ) * θ) +
       fourierSin f (m + 2) * Real.sin (((m + 2 : ℕ) : ℝ) * θ)))
  have hterm_eq : (fun θ => dtnOp f θ * ∑' m : ℕ,
      (1 / ((m + 2 : ℕ) : ℝ)) *
        (fourierCos f (m + 2) * Real.cos (((m + 2 : ℕ) : ℝ) * θ) +
         fourierSin f (m + 2) * Real.sin (((m + 2 : ℕ) : ℝ) * θ))) =
      fun θ => ∑' m : ℕ, term m θ := funext fun _ => by rw [tsum_mul_left]
  rw [hterm_eq]
  have hcoeff_s : Summable (fun m : ℕ =>
      (1 / ((m + 2 : ℕ) : ℝ)) * (|fourierCos f (m + 2)| + |fourierSin f (m + 2)|)) := by
    have hshift := (summable_nat_add_iff 1).mpr (dtn_coeff_abs_summable hf_c2 hf_per)
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      (fun m => ?_) hshift
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
    have hfac : 1 / ((m + 2 : ℕ) : ℝ) ≤ |((((m + 1 + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 + 1 : ℕ) : ℝ))| := by
      have : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [this, abs_of_pos (div_pos (by nlinarith) (by positivity))]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    exact mul_le_mul_of_nonneg_right hfac (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have h_int_sum :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' m : ℕ, term m θ =
      ∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), term m θ := by
    refine intervalIntegral_tsum_of_bound
      (B := fun m => M * ((1 / ((m + 2 : ℕ) : ℝ)) * (|fourierCos f (m + 2)| + |fourierSin f (m + 2)|)))
      (fun m => by dsimp only [term]; fun_prop)
      (fun m => by positivity)
      (hcoeff_s.mul_left M)
      (fun m θ hθ => ?_)
    dsimp only [term]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ))]
    refine mul_le_mul (hMu θ hθ) ?_ (by positivity) hM0
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |fourierCos f (m + 2) * Real.cos (((m + 2 : ℕ) : ℝ) * θ) +
            fourierSin f (m + 2) * Real.sin (((m + 2 : ℕ) : ℝ) * θ)|
        ≤ |fourierCos f (m + 2)| * |Real.cos (((m + 2 : ℕ) : ℝ) * θ)| +
          |fourierSin f (m + 2)| * |Real.sin (((m + 2 : ℕ) : ℝ) * θ)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |fourierCos f (m + 2)| + |fourierSin f (m + 2)| := by
            nlinarith [Real.abs_cos_le_one (((m + 2 : ℕ) : ℝ) * θ),
              Real.abs_sin_le_one (((m + 2 : ℕ) : ℝ) * θ),
              abs_nonneg (fourierCos f (m + 2)), abs_nonneg (fourierSin f (m + 2))]
  rw [h_int_sum, ← tsum_mul_left]
  unfold lambdaArea
  rw [← tsum_mul_left]
  congr 1; funext m
  have h1 : (fun θ => term m θ) = fun θ =>
      (1 / ((m + 2 : ℕ) : ℝ)) *
        (fourierCos f (m + 2) * (dtnOp f θ * Real.cos (((m + 2 : ℕ) : ℝ) * θ)) +
         fourierSin f (m + 2) * (dtnOp f θ * Real.sin (((m + 2 : ℕ) : ℝ) * θ))) := by
    funext θ; dsimp only [term]; ring
  rw [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_dtnOp_cos hf_c2 hf_per (m + 2) (by omega),
      integral_dtnOp_sin hf_c2 hf_per (m + 2) (by omega)]
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hm0 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpi0, hm0]

private lemma integral_conv_K_dtnOp_eq_zero {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * dtnOp f (θ - τ)) = 0 := by
  simp_rw [integral_K_mul_dtnOp_shift hf_c2 hf_per]
  let term : ℕ → ℝ → ℝ := fun m θ =>
    (1 / ((m + 2 : ℕ) : ℝ)) *
      (fourierCos f (m + 2) * Real.cos (((m + 2 : ℕ) : ℝ) * θ) +
       fourierSin f (m + 2) * Real.sin (((m + 2 : ℕ) : ℝ) * θ))
  have hcoeff_s : Summable (fun m : ℕ =>
      (1 / ((m + 2 : ℕ) : ℝ)) * (|fourierCos f (m + 2)| + |fourierSin f (m + 2)|)) := by
    have hshift := (summable_nat_add_iff 1).mpr (dtn_coeff_abs_summable hf_c2 hf_per)
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      (fun m => ?_) hshift
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
    have hfac : 1 / ((m + 2 : ℕ) : ℝ) ≤ |((((m + 1 + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 + 1 : ℕ) : ℝ))| := by
      have : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [this, abs_of_pos (div_pos (by nlinarith) (by positivity))]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    exact mul_le_mul_of_nonneg_right hfac (add_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [intervalIntegral_tsum_of_bound (term := term)
      (B := fun m => (1 / ((m + 2 : ℕ) : ℝ)) * (|fourierCos f (m + 2)| + |fourierSin f (m + 2)|))
      (fun m => by dsimp only [term]; fun_prop)
      (fun m => by positivity)
      hcoeff_s
      (fun m θ _ => by
        dsimp only [term]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |fourierCos f (m + 2) * Real.cos (((m + 2 : ℕ) : ℝ) * θ) +
                fourierSin f (m + 2) * Real.sin (((m + 2 : ℕ) : ℝ) * θ)|
            ≤ |fourierCos f (m + 2)| * |Real.cos (((m + 2 : ℕ) : ℝ) * θ)| +
              |fourierSin f (m + 2)| * |Real.sin (((m + 2 : ℕ) : ℝ) * θ)| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ |fourierCos f (m + 2)| + |fourierSin f (m + 2)| := by
                nlinarith [Real.abs_cos_le_one (((m + 2 : ℕ) : ℝ) * θ),
                  Real.abs_sin_le_one (((m + 2 : ℕ) : ℝ) * θ),
                  abs_nonneg (fourierCos f (m + 2)), abs_nonneg (fourierSin f (m + 2))])]
  have hzero : ∀ m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), term m θ = 0 := by
    intro m
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_nat_mul (m + 2) (by omega), integral_sin_nat_mul (m + 2)]
    ring
  rw [show (fun m : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi), term m θ) = fun _ => 0 from funext hzero, tsum_zero]

lemma muMinus_le_dtnOp {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (θ : ℝ) :
    0 ≤ dtnOp f θ + muMinus f := by
  have hu_cont : Continuous (dtnOp f) := dtnOp_continuous hf_c2 hf_per
  have hu_per : Function.Periodic (dtnOp f) (2 * Real.pi) := dtnOp_periodic f
  have hbdd : BddBelow (Set.image (dtnOp f) (Set.Icc 0 (2 * Real.pi))) :=
    (isCompact_Icc.image hu_cont).bddBelow
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    constructor
    · have hk := Int.floor_le (θ / (2 * Real.pi))
      have : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).mp hk
      linarith
    · have hk := Int.lt_floor_add_one (θ / (2 * Real.pi))
      have : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hk
      linarith
  have heq : dtnOp f θ = dtnOp f θ' := by
    have hshift : θ = θ' + (k : ℝ) * (2 * Real.pi) := by ring
    rw [hshift]
    exact hu_per.int_mul k θ'
  rw [heq]
  unfold muMinus
  have hle : sInf (Set.image (dtnOp f) (Set.Icc 0 (2 * Real.pi))) ≤ dtnOp f θ' :=
    csInf_le hbdd ⟨θ', hθ'_mem, rfl⟩
  linarith

/-- `C06`: Theorem 1.2(1) (`eq:pos-kernel`, Exact positive-kernel identity and universal
first-order instability of the unit disk). -/
theorem thm_1_2_positive_kernel_proved (f : ℝ → ℝ)
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (_hf_mean : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0)
    (hf_mode : ∃ m : ℕ, 2 ≤ m ∧ (fourierCos f m ≠ 0 ∨ fourierSin f m ≠ 0)) :
    0 < muMinus f ∧
    (∀ θ : ℝ, 0 ≤ dtnOp f θ + muMinus f) ∧
    deltaCrit f =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ τ in (0 : ℝ)..(2 * Real.pi),
            posKernel τ * (dtnOp f θ + muMinus f) * (dtnOp f (θ - τ) + muMinus f) ∧
    0 < deltaCrit f := by
  have hu_cont : Continuous (dtnOp f) := dtnOp_continuous hf_c2 hf_per
  have hu_per : Function.Periodic (dtnOp f) (2 * Real.pi) := dtnOp_periodic f
  have hK_cont : Continuous dtnKernelK := by unfold dtnKernelK posKernel; fun_prop
  have hw_nn : ∀ θ : ℝ, 0 ≤ dtnOp f θ + muMinus f := muMinus_le_dtnOp hf_c2 hf_per
  obtain ⟨m₀, hm₀2, hm₀_ne⟩ := hf_mode
  have hu_not_zero : ∃ θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), dtnOp f θ₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcoeff_fac : (((m₀ : ℝ) ^ 2 - 1) / (m₀ : ℝ)) ≠ 0 := by
      have hm2r : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀2
      exact div_ne_zero (by nlinarith) (by positivity)
    rcases hm₀_ne with hc | hs
    · have hint := integral_dtnOp_cos hf_c2 hf_per m₀ (by omega)
      have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), dtnOp f θ * Real.cos ((m₀ : ℝ) * θ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ hθ => by
          have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
            rwa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
          rw [hall θ hθ', zero_mul], intervalIntegral.integral_zero]
      rw [hzero] at hint
      exact mul_ne_zero (ne_of_gt Real.pi_pos) (mul_ne_zero hcoeff_fac hc) hint.symm
    · have hint := integral_dtnOp_sin hf_c2 hf_per m₀ (by omega)
      have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), dtnOp f θ * Real.sin ((m₀ : ℝ) * θ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ hθ => by
          have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
            rwa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
          rw [hall θ hθ', zero_mul], intervalIntegral.integral_zero]
      rw [hzero] at hint
      exact mul_ne_zero (ne_of_gt Real.pi_pos) (mul_ne_zero hcoeff_fac hs) hint.symm
  have hmu_pos : 0 < muMinus f := by
    have hmin_lt : sInf (Set.image (dtnOp f) (Set.Icc 0 (2 * Real.pi))) < 0 := by
      by_contra hge
      push Not at hge
      have hall_nn : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), 0 ≤ dtnOp f θ := fun θ hθ =>
        le_trans hge (csInf_le (isCompact_Icc.image hu_cont).bddBelow ⟨θ, ⟨le_of_lt hθ.1, hθ.2⟩, rfl⟩)
      obtain ⟨θ₁, hθ₁, hne⟩ := hu_not_zero
      have hpos1 : 0 < dtnOp f θ₁ :=
        lt_of_le_of_ne (le_trans hge (csInf_le (isCompact_Icc.image hu_cont).bddBelow ⟨θ₁, hθ₁, rfl⟩)) (Ne.symm hne)
      have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), dtnOp f θ :=
        intervalIntegral.integral_pos (by positivity) hu_cont.continuousOn hall_nn ⟨θ₁, hθ₁, hpos1⟩
      linarith [integral_dtnOp_eq_zero hf_c2 hf_per]
    unfold muMinus
    linarith
  let w : ℝ → ℝ := fun θ => dtnOp f θ + muMinus f
  have hw_cont : Continuous w := hu_cont.add continuous_const
  have hw_per : Function.Periodic w (2 * Real.pi) := fun θ => by
    dsimp only [w]; rw [hu_per θ]
  have hint_w : ∀ θ : ℝ, ∫ τ in (0 : ℝ)..(2 * Real.pi), w (θ - τ) = 2 * Real.pi * muMinus f := by
    intro θ
    have hshift : ∫ τ in (0 : ℝ)..(2 * Real.pi), w (θ - τ) =
        ∫ x in (θ - 2 * Real.pi)..θ, w x := by
      have h := intervalIntegral.integral_comp_sub_left w θ (a := (0 : ℝ)) (b := 2 * Real.pi)
      rwa [sub_zero] at h
    rw [hshift]
    have hper_int := hw_per.intervalIntegral_add_eq (θ - 2 * Real.pi) 0
    have heq1 : (θ - 2 * Real.pi) + 2 * Real.pi = θ := by ring
    have heq2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    rw [heq1, heq2] at hper_int
    rw [hper_int]
    dsimp only [w]
    rw [intervalIntegral.integral_add (cont_int hu_cont) (cont_int continuous_const),
        integral_dtnOp_eq_zero hf_c2 hf_per, zero_add, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hK_w : (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * w θ * w (θ - τ) = lambdaArea f := by
    have hinner : ∀ θ : ℝ,
        ∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * w θ * w (θ - τ) =
        w θ * (∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * dtnOp f (θ - τ)) := by
      intro θ
      have h1 : (fun τ => dtnKernelK τ * w θ * w (θ - τ)) =
          fun τ => w θ * (dtnKernelK τ * dtnOp f (θ - τ) + muMinus f * dtnKernelK τ) := by
        funext τ; dsimp only [w]; ring
      rw [h1, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
          intervalIntegral.integral_const_mul, integral_dtnKernelK_eq_zero, mul_zero, add_zero]
    simp_rw [hinner]
    have houter : (fun θ => w θ * ∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * dtnOp f (θ - τ)) =
        fun θ => dtnOp f θ * (∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * dtnOp f (θ - τ)) +
          muMinus f * (∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * dtnOp f (θ - τ)) := by
      funext θ; dsimp only [w]; ring
    have hconv_cont : Continuous (fun θ => ∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * dtnOp f (θ - τ)) := by
      have hcomp : Continuous (fun p : ℝ × ℝ => dtnKernelK p.2 * dtnOp f (p.1 - p.2)) :=
        (hK_cont.comp continuous_snd).mul (hu_cont.comp (continuous_fst.sub continuous_snd))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp 0 (2 * Real.pi)
    rw [houter,
        intervalIntegral.integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
        intervalIntegral.integral_const_mul, integral_conv_K_dtnOp_eq_zero hf_c2 hf_per,
        mul_zero, add_zero]
    exact double_integral_K_dtnOp hf_c2 hf_per
  have hp_cont : Continuous posKernel := by unfold posKernel; fun_prop
  have hid : deltaCrit f =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ τ in (0 : ℝ)..(2 * Real.pi),
            posKernel τ * w θ * w (θ - τ) := by
    have hexpand : ∀ θ : ℝ,
        ∫ τ in (0 : ℝ)..(2 * Real.pi), dtnKernelK τ * w θ * w (θ - τ) =
        (1 / (2 * Real.pi)) * (w θ * (2 * Real.pi * muMinus f) -
          ∫ τ in (0 : ℝ)..(2 * Real.pi), posKernel τ * w θ * w (θ - τ)) := by
      intro θ
      have h1 : (fun τ => dtnKernelK τ * w θ * w (θ - τ)) =
          fun τ => (1 / (2 * Real.pi)) * (w θ * w (θ - τ) - posKernel τ * w θ * w (θ - τ)) := by
        funext τ; unfold dtnKernelK; ring
      rw [h1, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (cont_int (by fun_prop)) (cont_int (by fun_prop)),
          intervalIntegral.integral_const_mul, hint_w θ]
    simp_rw [hexpand] at hK_w
    have hpos_conv_cont : Continuous (fun θ => ∫ τ in (0 : ℝ)..(2 * Real.pi), posKernel τ * w θ * w (θ - τ)) := by
      have hcomp : Continuous (fun p : ℝ × ℝ => posKernel p.2 * w p.1 * w (p.1 - p.2)) :=
        ((hp_cont.comp continuous_snd).mul (hw_cont.comp continuous_fst)).mul
          (hw_cont.comp (continuous_fst.sub continuous_snd))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp 0 (2 * Real.pi)
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (cont_int (by fun_prop)) (cont_int hpos_conv_cont),
        intervalIntegral.integral_mul_const] at hK_w
    have hw_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ = 2 * Real.pi * muMinus f := by
      dsimp only [w]
      rw [intervalIntegral.integral_add (cont_int hu_cont) (cont_int continuous_const),
          integral_dtnOp_eq_zero hf_c2 hf_per, zero_add, intervalIntegral.integral_const]
      simp [smul_eq_mul]
    rw [hw_int] at hK_w
    have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    unfold deltaCrit
    rw [← hK_w]
    field_simp [hpi0]
    ring
  have hpos_int : 0 < deltaCrit f := by
    rw [hid]
    refine mul_pos (by positivity) ?_
    have hp_nn : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ posKernel τ := by
      intro τ hτ
      unfold posKernel
      rcases le_or_gt τ Real.pi with hle | hgt
      · exact mul_nonneg (by linarith) (Real.sin_nonneg_of_mem_Icc ⟨hτ.1, hle⟩)
      · have hsin_le : Real.sin τ ≤ 0 := by
          have h := Real.sin_nonneg_of_mem_Icc (x := τ - Real.pi) ⟨by linarith, by linarith [hτ.2]⟩
          rw [Real.sin_sub_pi] at h
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hsin_le
    have hG_cont : Continuous (fun θ => ∫ τ in (0 : ℝ)..(2 * Real.pi), posKernel τ * w θ * w (θ - τ)) := by
      have hcomp : Continuous (fun p : ℝ × ℝ => posKernel p.2 * w p.1 * w (p.1 - p.2)) :=
        ((hp_cont.comp continuous_snd).mul (hw_cont.comp continuous_fst)).mul
          (hw_cont.comp (continuous_fst.sub continuous_snd))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp 0 (2 * Real.pi)
    have hG_nn : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        0 ≤ ∫ τ in (0 : ℝ)..(2 * Real.pi), posKernel τ * w θ * w (θ - τ) := fun θ _ =>
      intervalIntegral.integral_nonneg (by positivity) fun τ hτ =>
        mul_nonneg (mul_nonneg (hp_nn τ hτ) (hw_nn θ)) (hw_nn (θ - τ))
    have hex_wpos : ∃ θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < w θ₀ := by
      by_contra hall
      push Not at hall
      have hneg_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), -w θ :=
        intervalIntegral.integral_nonneg (by positivity) fun θ hθ => by linarith [hall θ hθ]
      rw [intervalIntegral.integral_neg] at hneg_nn
      have hw_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ = 2 * Real.pi * muMinus f := by
        dsimp only [w]
        rw [intervalIntegral.integral_add (cont_int hu_cont) (cont_int continuous_const),
            integral_dtnOp_eq_zero hf_c2 hf_per, zero_add, intervalIntegral.integral_const]
        simp [smul_eq_mul]
      rw [hw_int] at hneg_nn
      nlinarith [Real.pi_pos]
    obtain ⟨θ₀, hθ₀_mem, hw₀_pos⟩ := hex_wpos
    have hnhds : ∀ᶠ τ in nhds (0 : ℝ), 0 < w (θ₀ - τ) := by
      have hc : ContinuousAt (fun τ => w (θ₀ - τ)) 0 :=
        (hw_cont.comp (continuous_const.sub continuous_id)).continuousAt
      have h0 : 0 < w (θ₀ - 0) := by simpa using hw₀_pos
      exact hc.eventually (lt_mem_nhds h0)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
    let τ₀ : ℝ := min (δ / 2) (Real.pi / 2)
    have hτ₀_pos : 0 < τ₀ := lt_min (by linarith) (by positivity)
    have hτ₀_lt_pi : τ₀ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have hτ₀_mem : τ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hτ₀_pos, by linarith [Real.pi_pos]⟩
    have hw_shift_pos : 0 < w (θ₀ - τ₀) := by
      apply hδ
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hp_pos : 0 < posKernel τ₀ := by
      unfold posKernel
      exact mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hτ₀_pos hτ₀_lt_pi)
    have hG_pos : 0 < ∫ τ in (0 : ℝ)..(2 * Real.pi), posKernel τ * w θ₀ * w (θ₀ - τ) := by
      refine intervalIntegral.integral_pos (by positivity)
        (by fun_prop : Continuous (fun τ => posKernel τ * w θ₀ * w (θ₀ - τ))).continuousOn
        (fun τ hτ => mul_nonneg (mul_nonneg (hp_nn τ ⟨le_of_lt hτ.1, hτ.2⟩) (hw_nn θ₀)) (hw_nn (θ₀ - τ)))
        ⟨τ₀, hτ₀_mem, mul_pos (mul_pos hp_pos hw₀_pos) hw_shift_pos⟩
    exact intervalIntegral.integral_pos (by positivity) hG_cont.continuousOn hG_nn ⟨θ₀, hθ₀_mem, hG_pos⟩
  exact ⟨hmu_pos, hw_nn, hid, hpos_int⟩

/-! ### Exact Ellipse Constant `δ_crit(cos 2θ) = 15/8` (Used in `C02`) -/

lemma deltaCrit_cos_two : deltaCrit (fun θ => Real.cos (2 * θ)) = (15 : ℝ) / 8 := by
  let f : ℝ → ℝ := fun θ => Real.cos (2 * θ)
  have hfc : ∀ m : ℕ, 1 ≤ m → fourierCos f m = if m = 2 then 1 else 0 := by
    intro m hm
    unfold fourierCos
    have h := integral_cos_mul_cos 2 m (by omega) hm
    have h2 : (fun θ : ℝ => f θ * Real.cos ((m : ℝ) * θ)) =
        fun θ => Real.cos ((2 : ℕ) * θ) * Real.cos ((m : ℝ) * θ) := by
      funext θ; dsimp only [f]; norm_num
    rw [h2, h]
    by_cases hm2 : m = 2
    · subst hm2; simp [ne_of_gt Real.pi_pos]
    · have h2m : (2 : ℕ) ≠ m := Ne.symm hm2
      simp [hm2, h2m]
  have hfs : ∀ m : ℕ, fourierSin f m = 0 := by
    intro m
    unfold fourierSin
    have h := integral_cos_mul_sin 2 m
    have h2 : (fun θ : ℝ => f θ * Real.sin ((m : ℝ) * θ)) =
        fun θ => Real.cos ((2 : ℕ) * θ) * Real.sin ((m : ℝ) * θ) := by
      funext θ; dsimp only [f]; norm_num
    rw [h2, h, mul_zero]
  have hdtn : ∀ θ : ℝ, dtnOp f θ = (3 / 2 : ℝ) * Real.cos (2 * θ) := by
    intro θ
    unfold dtnOp
    have hterm : ∀ m : ℕ,
        ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / ((m + 1 : ℕ) : ℝ)) *
          (fourierCos f (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
           fourierSin f (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) =
        if m = 1 then (3 / 2 : ℝ) * Real.cos (2 * θ) else 0 := by
      intro m
      rw [hfc (m + 1) (by omega), hfs (m + 1)]
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      · have hm2 : m + 1 ≠ 2 := by omega
        simp [hm1, hm2]
    simp_rw [hterm]
    exact tsum_ite_eq 1 _
  have hmu : muMinus f = 3 / 2 := by
    unfold muMinus
    have himg : sInf (Set.image (dtnOp f) (Set.Icc 0 (2 * Real.pi))) = -(3 / 2 : ℝ) := by
      apply le_antisymm
      · refine csInf_le ?_ ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
        · refine ⟨-(3 / 2 : ℝ), ?_⟩
          rintro _ ⟨θ, _, rfl⟩
          rw [hdtn θ]
          nlinarith [Real.neg_one_le_cos (2 * θ)]
        · rw [hdtn (Real.pi / 2), show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]; ring
      · refine le_csInf ⟨dtnOp f 0, 0, ⟨le_rfl, by positivity⟩, rfl⟩ ?_
        rintro _ ⟨θ, _, rfl⟩
        rw [hdtn θ]
        nlinarith [Real.neg_one_le_cos (2 * θ)]
    rw [himg]; ring
  have hlam : lambdaArea f = 3 / 8 := by
    unfold lambdaArea
    have hterm : ∀ m : ℕ,
        ((((m + 2 : ℕ) : ℝ) ^ 2 - 1) / ((m + 2 : ℕ) : ℝ) ^ 2) *
          ((fourierCos f (m + 2)) ^ 2 + (fourierSin f (m + 2)) ^ 2) =
        if m = 0 then (3 : ℝ) / 4 else 0 := by
      intro m
      rw [hfc (m + 2) (by omega), hfs (m + 2)]
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · simp [hm0]
    simp_rw [hterm, tsum_ite_eq 0 _]
    norm_num
  unfold deltaCrit
  rw [hmu, hlam]
  norm_num

end LopezCMC.Proofs
