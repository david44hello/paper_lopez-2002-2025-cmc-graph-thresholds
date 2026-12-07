module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LopezCMC.Defs.NearDisk
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Track A.1: Unit Hemisphere Non-Vacuity (`C01`), Lemma 2.1 (`C10`), & Theorem 2.3 Step 1 (`C11`)

Unconditional proofs of:
- `hemisphere_is_cmc1_sol_proved` (`C01`): the upper unit hemisphere solves the normalized
  CMC-1 Dirichlet problem on `unitDisk`.
- `lem_2_1_pointwise_gradient_proved` (`C10`): pointwise `v ≤ N₃ ≤ 1` gradient and auxiliary
  Lipschitz bounds.
- `thm_2_3_shifted_transversality_proved` (`C11`): shifted-origin transversality
  `⟨P - O_a, N⟩ ≥ 1/4` and radial-graph gradient bound `|∇ u| ≤ √63 < 8`.
-/

namespace LopezCMC.Proofs

open LopezCMC

private lemma unitDisk_isOpen : IsOpen unitDisk := by
  have hc : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  exact isOpen_lt hc continuous_const

private lemma hemisphereGraph_hasDerivAt_fst {p : ℝ × ℝ} (hp : p ∈ unitDisk) :
    HasDerivAt (fun t => hemisphereGraph (t, p.2))
      (-p.1 / Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)) p.1 := by
  have hpos : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by
    change p.1 ^ 2 + p.2 ^ 2 < 1 at hp; linarith
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2 - p.2 ^ 2) (-2 * p.1) p.1 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p.1) p.1 := by
      simpa using (hasDerivAt_pow 2 p.1)
    have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * p.1)) p.1 := h1.const_sub 1
    have h3 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 - p.2 ^ 2) (-(2 * p.1)) p.1 := h2.sub_const (p.2 ^ 2)
    convert h3 using 1; ring
  have hsqrt := hinner.sqrt (ne_of_gt hpos)
  change HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2 - p.2 ^ 2)) _ p.1
  convert hsqrt using 1
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

private lemma hemisphereGraph_hasDerivAt_snd {p : ℝ × ℝ} (hp : p ∈ unitDisk) :
    HasDerivAt (fun t => hemisphereGraph (p.1, t))
      (-p.2 / Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)) p.2 := by
  have hpos : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by
    change p.1 ^ 2 + p.2 ^ 2 < 1 at hp; linarith
  have hinner : HasDerivAt (fun t : ℝ => 1 - p.1 ^ 2 - t ^ 2) (-2 * p.2) p.2 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p.2) p.2 := by
      simpa using (hasDerivAt_pow 2 p.2)
    have h2 : HasDerivAt (fun t : ℝ => (1 - p.1 ^ 2) - t ^ 2) (-(2 * p.2)) p.2 :=
      h1.const_sub (1 - p.1 ^ 2)
    convert h2 using 1; ring
  have hsqrt := hinner.sqrt (ne_of_gt hpos)
  change HasDerivAt (fun t : ℝ => Real.sqrt (1 - p.1 ^ 2 - t ^ 2)) _ p.2
  convert hsqrt using 1
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

private lemma hemisphereGraph_cmcFlux {p : ℝ × ℝ} (hp : p ∈ unitDisk) :
    cmcFlux (grad2D hemisphereGraph p) = (-p.1, -p.2) := by
  have hpos : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by
    change p.1 ^ 2 + p.2 ^ 2 < 1 at hp; linarith
  have hspos : 0 < Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) ^ 2 = 1 - p.1 ^ 2 - p.2 ^ 2 :=
    Real.sq_sqrt (le_of_lt hpos)
  have hg1 : (grad2D hemisphereGraph p).1 = -p.1 / Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) :=
    (hemisphereGraph_hasDerivAt_fst hp).deriv
  have hg2 : (grad2D hemisphereGraph p).2 = -p.2 / Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) :=
    (hemisphereGraph_hasDerivAt_snd hp).deriv
  have hrad :
      1 + (grad2D hemisphereGraph p).1 ^ 2 + (grad2D hemisphereGraph p).2 ^ 2 =
      1 / (1 - p.1 ^ 2 - p.2 ^ 2) := by
    rw [hg1, hg2]
    field_simp [ne_of_gt hspos, ne_of_gt hpos]
    rw [hsq]
    ring
  have hsqrt_rad :
      Real.sqrt (1 + (grad2D hemisphereGraph p).1 ^ 2 + (grad2D hemisphereGraph p).2 ^ 2) =
      1 / Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) := by
    rw [hrad, Real.sqrt_div zero_le_one, Real.sqrt_one]
  refine Prod.ext ?_ ?_
  · change (grad2D hemisphereGraph p).1 /
        Real.sqrt (1 + (grad2D hemisphereGraph p).1 ^ 2 + (grad2D hemisphereGraph p).2 ^ 2) = -p.1
    rw [hsqrt_rad, hg1]
    field_simp [ne_of_gt hspos]
  · change (grad2D hemisphereGraph p).2 /
        Real.sqrt (1 + (grad2D hemisphereGraph p).1 ^ 2 + (grad2D hemisphereGraph p).2 ^ 2) = -p.2
    rw [hsqrt_rad, hg2]
    field_simp [ne_of_gt hspos]

/-- `C01`: The upper unit hemisphere solves the normalized CMC-1 Dirichlet problem on `unitDisk`. -/
theorem hemisphere_is_cmc1_sol_proved :
    IsClassicalCMC1Sol unitDisk hemisphereGraph ∧ HasClassicalCMC1 unitDisk := by
  have hsol : IsClassicalCMC1Sol unitDisk hemisphereGraph := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      have hpos : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by
        change p.1 ^ 2 + p.2 ^ 2 < 1 at hp; linarith
      have hf : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => 1 - q.1 ^ 2 - q.2 ^ 2) p :=
        ((contDiffAt_const.sub (contDiffAt_fst.pow 2)).sub (contDiffAt_snd.pow 2))
      exact (hf.sqrt (ne_of_gt hpos)).contDiffWithinAt
    · have hc : Continuous hemisphereGraph :=
        Real.continuous_sqrt.comp
          ((continuous_const.sub (continuous_fst.pow 2)).sub (continuous_snd.pow 2))
      exact hc.continuousOn
    · intro x hx
      have hcl : x ∈ closure unitDisk := hx.1
      have hnot : x ∉ unitDisk := by
        have hmem : x ∉ interior unitDisk := hx.2
        rwa [unitDisk_isOpen.interior_eq] at hmem
      have hle : x.1 ^ 2 + x.2 ^ 2 ≤ 1 := by
        have hsub : closure unitDisk ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
          apply closure_minimal
          · intro p hp; exact le_of_lt (show p.1 ^ 2 + p.2 ^ 2 < 1 from hp)
          · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
        exact hsub hcl
      have hge : 1 ≤ x.1 ^ 2 + x.2 ^ 2 := not_lt.mp hnot
      have heq : 1 - x.1 ^ 2 - x.2 ^ 2 = 0 := by linarith
      simp [hemisphereGraph, heq]
    · intro x hx
      have hnhds1 : ∀ᶠ t in nhds x.1, (t, x.2) ∈ unitDisk := by
        have hc : Continuous (fun t : ℝ => (t, x.2)) := continuous_id.prodMk continuous_const
        exact hc.continuousAt.preimage_mem_nhds (unitDisk_isOpen.mem_nhds hx)
      have hnhds2 : ∀ᶠ t in nhds x.2, (x.1, t) ∈ unitDisk := by
        have hc : Continuous (fun t : ℝ => (x.1, t)) := continuous_const.prodMk continuous_id
        exact hc.continuousAt.preimage_mem_nhds (unitDisk_isOpen.mem_nhds hx)
      have hev1 : (fun t => (cmcFlux (grad2D hemisphereGraph (t, x.2))).1) =ᶠ[nhds x.1]
          (fun t => -t) :=
        hnhds1.mono fun t ht => by
          dsimp only
          rw [hemisphereGraph_cmcFlux ht]
      have hev2 : (fun t => (cmcFlux (grad2D hemisphereGraph (x.1, t))).2) =ᶠ[nhds x.2]
          (fun t => -t) :=
        hnhds2.mono fun t ht => by
          dsimp only
          rw [hemisphereGraph_cmcFlux ht]
      have hd1 : deriv (fun t => (cmcFlux (grad2D hemisphereGraph (t, x.2))).1) x.1 = -1 := by
        rw [hev1.deriv_eq]
        exact (hasDerivAt_id x.1).neg.deriv
      have hd2 : deriv (fun t => (cmcFlux (grad2D hemisphereGraph (x.1, t))).2) x.2 = -1 := by
        rw [hev2.deriv_eq]
        exact (hasDerivAt_id x.2).neg.deriv
      change deriv (fun t => (cmcFlux (grad2D hemisphereGraph (t, x.2))).1) x.1 +
        deriv (fun t => (cmcFlux (grad2D hemisphereGraph (x.1, t))).2) x.2 = -2
      rw [hd1, hd2]
      norm_num
  exact ⟨hsol, ⟨hemisphereGraph, hsol⟩⟩

/-- `C10`: Lemma 2.1(1)--(2) pointwise gradient and auxiliary Lipschitz bounds. -/
theorem lem_2_1_pointwise_gradient_proved (v g : ℝ) (hv : 0 < v)
    (hle : v ≤ 1 / Real.sqrt (1 + g ^ 2)) :
    v ≤ 1 ∧
    |g| ≤ Real.sqrt (1 - v ^ 2) / v ∧
    ∀ η : ℝ, 0 < η → v * |g| / Real.sqrt (1 + η - v ^ 2) ≤ 1 := by
  have hrad_ge1 : 1 ≤ 1 + g ^ 2 := by nlinarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + g ^ 2) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hrad_ge1
  have hsqrt_pos : 0 < Real.sqrt (1 + g ^ 2) := lt_of_lt_of_le zero_lt_one hsqrt_ge1
  have hv_le1 : v ≤ 1 := le_trans hle (div_le_one_of_le₀ hsqrt_ge1 (le_of_lt hsqrt_pos))
  have hvsq : v ^ 2 * (1 + g ^ 2) ≤ 1 := by
    have hmul : v * Real.sqrt (1 + g ^ 2) ≤ 1 := (le_div_iff₀ hsqrt_pos).mp hle
    have hsq : (v * Real.sqrt (1 + g ^ 2)) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (le_of_lt hv) (le_of_lt hsqrt_pos)) hmul 2
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + g ^ 2), one_pow] at hsq
    exact hsq
  have hvg_sq : (v * |g|) ^ 2 ≤ 1 - v ^ 2 := by
    rw [mul_pow, sq_abs]
    linarith
  have hvg : v * |g| ≤ Real.sqrt (1 - v ^ 2) := by
    rw [← Real.sqrt_sq (mul_nonneg (le_of_lt hv) (abs_nonneg g))]
    exact Real.sqrt_le_sqrt hvg_sq
  have hgrad : |g| ≤ Real.sqrt (1 - v ^ 2) / v := by
    rw [le_div_iff₀ hv, mul_comm]
    exact hvg
  refine ⟨hv_le1, hgrad, fun η hη => ?_⟩
  have hden_pos : 0 < 1 + η - v ^ 2 := by nlinarith
  have hden_sqrt : Real.sqrt (1 - v ^ 2) ≤ Real.sqrt (1 + η - v ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact (div_le_one (Real.sqrt_pos.mpr hden_pos)).mpr (le_trans hvg hden_sqrt)

/-- `C11`: Theorem 2.3 Step 1 shifted-origin transversality and radial-graph gradient bound. -/
theorem thm_2_3_shifted_transversality_proved :
    (∀ (r v gnorm radDot : ℝ),
      (1 / 2 : ℝ) ≤ r → 0 < v → 0 ≤ gnorm → (1 / 2 : ℝ) * gnorm < radDot →
      (1 / 4 : ℝ) ≤ (r * radDot + v + (1 / 4 : ℝ)) / Real.sqrt (1 + gnorm ^ 2)) ∧
    (∀ (eu supp gradNorm : ℝ),
      0 < supp → (1 / 4 : ℝ) ≤ supp → 0 ≤ eu → eu ≤ 2 → 0 ≤ gradNorm →
      Real.sqrt (1 + gradNorm ^ 2) = eu / supp →
      gradNorm ≤ Real.sqrt 63 ∧ gradNorm < 8) := by
  constructor
  · intro r v gnorm radDot hr hv hgn hcone
    have hrad_pos : 0 < Real.sqrt (1 + gnorm ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    rw [le_div_iff₀ hrad_pos]
    have hnum : (1 / 4 : ℝ) * gnorm + (1 / 4 : ℝ) ≤ r * radDot + v + (1 / 4 : ℝ) := by
      have h1 : (1 / 4 : ℝ) * gnorm ≤ r * radDot := by nlinarith
      linarith
    have hsq_le : Real.sqrt (1 + gnorm ^ 2) ≤ 1 + gnorm := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + gnorm)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  · intro eu supp gradNorm hsupp_pos hsupp_ge heu_nn heu_le hgn_nn heq
    have hdiv_le : eu / supp ≤ 8 := by
      rw [div_le_iff₀ hsupp_pos]
      linarith
    have hsqrt_le : Real.sqrt (1 + gradNorm ^ 2) ≤ 8 := heq ▸ hdiv_le
    have hsq : 1 + gradNorm ^ 2 ≤ 64 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 + gradNorm ^ 2)] at h1
      linarith
    have hle63 : gradNorm ≤ Real.sqrt 63 := by
      rw [← Real.sqrt_sq hgn_nn]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlt8 : gradNorm < 8 := by
      have h63 : Real.sqrt 63 < Real.sqrt 64 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h64 : Real.sqrt 64 = 8 := by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    exact ⟨hle63, hlt8⟩

end LopezCMC.Proofs
