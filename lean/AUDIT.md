# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 22 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `LopezCMC.Paper.app_c_elem_circumradius_core` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.app_c_elem_circumradius_existence` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.hemisphere_is_cmc1_sol` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.lem_2_1_pointwise_gradient` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.lem_3_1_jacobi_eigenfuncs` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.lem_5_1_half_cylinder_pde` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.sec_1_isoperimetric_chain` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.sec_6_barbosa_lower_branch` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.sec_7_width_necessity` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_1_ellipse_core` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_1_ellipses_nonexistence` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_1_poisson_core` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_1_poisson_nonexistence` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_2_dichotomy` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_2_fourier_cancel` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_2_positive_kernel` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_3_golden_envelope` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_3_golden_existence` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_3_golden_height_and_rmax` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_4_circumradius_core` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_1_4_circumradius_existence` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `LopezCMC.Paper.thm_2_3_shifted_transversality` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
