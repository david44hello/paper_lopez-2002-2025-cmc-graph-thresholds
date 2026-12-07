module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.NearDisk
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Track A.2: Exact Hemisphere Jacobi Eigenfunctions and DtN Spectrum (`C09`, Lemma 3.1(1))

Unconditional proof of `lem_3_1_jacobi_eigenfuncs_proved`:
for every integer `m ≥ 1`, `u_m(t) = jacobiRadial m t` satisfies the stereographic Jacobi ODE
`((1 + t²)² / 4) (u_m''(t) + u_m'(t)/t - m² u_m(t)/t²) + 2 u_m(t) = 0` on `(0, 1)`,
`u_m(1) = 1`, `HasDerivAt (jacobiRadial m) ((m² - 1)/m) 1`, and orthogonality
`∫₀^{2π} ψ_m(φ, θ) cos φ dθ = 0`.
-/

namespace LopezCMC.Proofs

open LopezCMC

private lemma jacobiRadial_eq (m : ℕ) (t : ℝ) :
    jacobiRadial m t =
      (1 / (m : ℝ)) * (((m : ℝ) - 1) * t ^ m + 2 * t ^ m / (1 + t ^ 2)) := by
  unfold jacobiRadial
  have hden : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp [hden]
  ring

private lemma jacobiRadial_hasDerivAt (m : ℕ) (t : ℝ) :
    HasDerivAt (jacobiRadial m)
      ((1 / (m : ℝ)) *
        (((m : ℝ) - 1) * ((m : ℝ) * t ^ (m - 1)) +
          ((2 * ((m : ℝ) * t ^ (m - 1))) * (1 + t ^ 2) - (2 * t ^ m) * (2 * t)) /
            (1 + t ^ 2) ^ 2)) t := by
  have hden : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hpow : HasDerivAt (fun x : ℝ => x ^ m) ((m : ℝ) * t ^ (m - 1)) t :=
    hasDerivAt_pow m t
  have h1 : HasDerivAt (fun x : ℝ => ((m : ℝ) - 1) * x ^ m)
      (((m : ℝ) - 1) * ((m : ℝ) * t ^ (m - 1))) t :=
    hpow.const_mul _
  have hnum : HasDerivAt (fun x : ℝ => 2 * x ^ m) (2 * ((m : ℝ) * t ^ (m - 1))) t :=
    hpow.const_mul 2
  have h2den : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact hsq.const_add 1
  have hquot : HasDerivAt (fun x : ℝ => (2 * x ^ m) / (1 + x ^ 2))
      (((2 * ((m : ℝ) * t ^ (m - 1))) * (1 + t ^ 2) - (2 * t ^ m) * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
    hnum.div h2den hden
  have htot := (h1.add hquot).const_mul (1 / (m : ℝ))
  have heq : (fun y : ℝ => (1 / (m : ℝ)) * ((((m : ℝ) - 1) * y ^ m) + 2 * y ^ m / (1 + y ^ 2))) =
      jacobiRadial m := funext fun x => (jacobiRadial_eq m x).symm
  rw [← heq]
  exact htot

private lemma jacobiRadial_deriv (m : ℕ) (t : ℝ) :
    deriv (jacobiRadial m) t =
      (1 / (m : ℝ)) *
        (((m : ℝ) - 1) * ((m : ℝ) * t ^ (m - 1)) +
          ((2 * ((m : ℝ) * t ^ (m - 1))) * (1 + t ^ 2) - (2 * t ^ m) * (2 * t)) /
            (1 + t ^ 2) ^ 2) :=
  (jacobiRadial_hasDerivAt m t).deriv

private lemma jacobiRadial_second_deriv (m : ℕ) (t : ℝ) :
    HasDerivAt (deriv (jacobiRadial m))
      ((1 / (m : ℝ)) *
        (((m : ℝ) - 1) * ((m : ℝ) * (((m - 1 : ℕ) : ℝ) * t ^ (m - 2))) +
          ((2 * ((m : ℝ) * (((m - 1 : ℕ) : ℝ) * t ^ (m - 2))) * (1 + t ^ 2) +
            (2 * ((m : ℝ) * t ^ (m - 1))) * (2 * t) -
            (4 * (((m + 1 : ℕ) : ℝ) * t ^ m))) * (1 + t ^ 2) ^ 2 -
            ((2 * ((m : ℝ) * t ^ (m - 1))) * (1 + t ^ 2) - 4 * t ^ (m + 1)) *
              (2 * (1 + t ^ 2) * (2 * t))) / (1 + t ^ 2) ^ 4)) t := by
  have hden : (1 + t ^ 2) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hfn : deriv (jacobiRadial m) = fun x =>
      (1 / (m : ℝ)) *
        (((m : ℝ) - 1) * ((m : ℝ) * x ^ (m - 1)) +
          ((2 * ((m : ℝ) * x ^ (m - 1))) * (1 + x ^ 2) - 4 * x ^ (m + 1)) /
            (1 + x ^ 2) ^ 2) := by
    funext x
    rw [jacobiRadial_deriv]
    congr 2; congr 1; congr 1
    rw [pow_succ]; ring
  rw [hfn]
  have hp1 : HasDerivAt (fun x : ℝ => x ^ (m - 1)) (((m - 1 : ℕ) : ℝ) * t ^ (m - 2)) t := by
    simpa [Nat.sub_sub] using hasDerivAt_pow (m - 1) t
  have hp2 : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
    simpa using hasDerivAt_pow (m + 1) t
  have hq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact hsq.const_add 1
  have hq2 : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 2) (2 * (1 + t ^ 2) * (2 * t)) t := by
    have := hq.pow 2
    convert this using 1
    · ring
  have hterm1 : HasDerivAt (fun x : ℝ => ((m : ℝ) - 1) * ((m : ℝ) * x ^ (m - 1)))
      (((m : ℝ) - 1) * ((m : ℝ) * (((m - 1 : ℕ) : ℝ) * t ^ (m - 2)))) t :=
    (hp1.const_mul (m : ℝ)).const_mul ((m : ℝ) - 1)
  have hnumA : HasDerivAt (fun x : ℝ => (2 * ((m : ℝ) * x ^ (m - 1))) * (1 + x ^ 2))
      ((2 * ((m : ℝ) * (((m - 1 : ℕ) : ℝ) * t ^ (m - 2)))) * (1 + t ^ 2) +
        (2 * ((m : ℝ) * t ^ (m - 1))) * (2 * t)) t :=
    ((hp1.const_mul (m : ℝ)).const_mul 2).mul hq
  have hnumB : HasDerivAt (fun x : ℝ => 4 * x ^ (m + 1)) (4 * (((m + 1 : ℕ) : ℝ) * t ^ m)) t :=
    hp2.const_mul 4
  have hquot : HasDerivAt
      (fun x : ℝ => ((2 * ((m : ℝ) * x ^ (m - 1))) * (1 + x ^ 2) - 4 * x ^ (m + 1)) / (1 + x ^ 2) ^ 2)
      ((((2 * ((m : ℝ) * (((m - 1 : ℕ) : ℝ) * t ^ (m - 2))) * (1 + t ^ 2) +
          (2 * ((m : ℝ) * t ^ (m - 1))) * (2 * t) -
          (4 * (((m + 1 : ℕ) : ℝ) * t ^ m))) * (1 + t ^ 2) ^ 2 -
          ((2 * ((m : ℝ) * t ^ (m - 1))) * (1 + t ^ 2) - 4 * t ^ (m + 1)) *
            (2 * (1 + t ^ 2) * (2 * t))) / ((1 + t ^ 2) ^ 2) ^ 2)) t :=
    (hnumA.sub hnumB).div hq2 hden
  have htot := (hterm1.add hquot).const_mul (1 / (m : ℝ))
  convert htot using 1
  ring

/-- `C09`: Lemma 3.1(1) exact hemisphere Jacobi eigenfunctions and DtN spectrum. -/
theorem lem_3_1_jacobi_eigenfuncs_proved (m : ℕ) (hm : 1 ≤ m) :
    (∀ t : ℝ, 0 < t → t < 1 →
      ((1 + t ^ 2) ^ 2 / 4) *
        (deriv (deriv (jacobiRadial m)) t + deriv (jacobiRadial m) t / t -
          ((m : ℝ) ^ 2 / t ^ 2) * jacobiRadial m t) +
      2 * jacobiRadial m t = 0) ∧
    jacobiRadial m 1 = 1 ∧
    HasDerivAt (jacobiRadial m) ((((m : ℝ) ^ 2 - 1) / (m : ℝ))) 1 ∧
    (∀ φ : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), jacobiEigenfunc m φ θ * Real.cos φ = 0) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht _
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hden : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
    rw [(jacobiRadial_second_deriv m t).deriv, jacobiRadial_deriv, jacobiRadial_eq]
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    have hm1_succ : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    rw [hm1_cast, hm1_succ]
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.cast_one, Nat.sub_self, pow_zero, pow_one, Nat.reduceSub, Nat.reduceAdd]
      field_simp [ht0, hden]
      ring
    · have hm2 : 2 ≤ m := by omega
      have hp1 : t ^ (m - 1) = t ^ (m - 2) * t := by
        rw [← pow_succ]; congr 1; omega
      have hp2 : t ^ m = t ^ (m - 2) * t ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have hp3 : t ^ (m + 1) = t ^ (m - 2) * t ^ 3 := by
        rw [← pow_add]; congr 1; omega
      rw [hp1, hp2, hp3]
      field_simp [hm0, ht0, hden]
      ring
  · unfold jacobiRadial
    simp only [one_pow, mul_one]
    field_simp [hm0]
    ring
  · have h := jacobiRadial_hasDerivAt m 1
    convert h using 1
    simp only [one_pow, mul_one]
    field_simp [hm0]
    ring
  · intro φ
    have hpull : (fun θ : ℝ => jacobiEigenfunc m φ θ * Real.cos φ) =
        fun θ => (jacobiRadial m (Real.tan (φ / 2)) * Real.cos φ) * Real.cos ((m : ℝ) * θ) := by
      funext θ; unfold jacobiEigenfunc; ring
    rw [hpull, intervalIntegral.integral_const_mul]
    have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) = 0 := by
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun x => Real.sin ((m : ℝ) * x) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ := by
        intro θ _
        have h1 : HasDerivAt (fun x : ℝ => (m : ℝ) * x) (m : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
        have h2 : HasDerivAt (fun x : ℝ => Real.sin ((m : ℝ) * x)) (Real.cos ((m : ℝ) * θ) * (m : ℝ)) θ :=
          (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ h1
        have h3 := h2.div_const (m : ℝ)
        convert h3 using 1
        field_simp [hm0]
      have hcont : Continuous (fun θ : ℝ => Real.cos ((m : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (2 * Real.pi))]
      have hsin2 : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
        rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * m)
      simp [hsin2]
    rw [hint, mul_zero]

end LopezCMC.Proofs
