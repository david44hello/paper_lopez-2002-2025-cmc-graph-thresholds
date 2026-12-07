# Comparator Check for `LopezCMCLean`

This directory contains the frozen pre-proof statement file (`Challenge.lean`), the comparator target list (`comparator.json`), and the Lake overlay (`lakefile.toml`) used to verify that `LopezCMC.Paper.Statements` proves every one of the 22 mapped declarations in `lean/CLAIM_MAP.tsv` with identical types and only Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`).

## Usage

From a clean working copy of `lean/`, copy `Challenge.lean`, `comparator.json`, and `lakefile.toml` into `lean/`, build `Challenge` and `LopezCMC`, and run:

```bash
lake comparator --config=comparator.json
```

For multi-kernel verification, pass `--paranoid` (exercising Lean default/paranoid alongside `lean4lean`, `nanoda`, `con-leche`, and `con-ron`) or point Comparator at an external standalone `nanoda 0.4.32` binary.
