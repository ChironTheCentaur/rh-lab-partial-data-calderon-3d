# Non-Vacuous Weak H^1 Half-Boundary Partial-Data 3D Calderon Uniqueness (Bukhgeim-Uhlmann) in Lean 4

Standalone Lean 4 (v4.36.0) + Mathlib formalization of the Bukhgeim-Uhlmann (2002) half-boundary partial-data 3D Calderon uniqueness theorem directly from non-vacuous Hilbert Sobolev weak H^1(Q_L) front-face DtN pairings, eliminating all C^2 Dirichlet solver assumptions.

## Verified Compared Theorems (`Palomar.Challenge` / `Palomar.Solution`)

- `PartialDataCalderon3DChallenge.exists_unique_weakIsoDirichletLift`
- `PartialDataCalderon3DChallenge.nonvacuous_partial_data_fourier_cone_zero_3D`
- `PartialDataCalderon3DChallenge.nonvacuous_partial_data_calderon_uniqueness_3D_H1`
- `PartialDataCalderon3DChallenge.nonvacuous_partial_data_calderon_3D_witness`

## Verification

Built and audited under Lean `4.36.0` and Mathlib `v4.36.0` (`337` `MathlibExt` modules, zero `sorry`, strictly standard axioms `{propext, Classical.choice, Quot.sound}`):

```bash
python3 check.py
lake build Palomar.Challenge
```

## License & Attribution

Original work Copyright 2026 Skyler Niedzielski, licensed under the Apache License, Version 2.0 (`LICENSE`).
Upstream helper modules from `facebookresearch/atlas-lean` retain their original Apache-2.0 notices (`NOTICE`, `LICENSE.atlas`).
