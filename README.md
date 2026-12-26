# Maximizing the Nonbacktracking Kemeny Constant at Fixed Cycle Rank

Jin Xu · [v2 preprint and reproducible computations](https://doi.org/10.5281/zenodo.25661746)

This proof repository covers a portion of the mathematics of the preprint.
See targets.json for the exact comparison targets and their source modules.
Use the pinned Lean toolchain and Lake dependencies. Run lake build to check
both files. Challenge.lean states the problems with the standard placeholders.
Solution.lean supplies their proofs independently. Only the latter is used
as evidence of a proof.

## What the comparison tests

- K02 and K12, Sections 2 and 3. A finite expansion advances deterministically
  until the next transition. First-hit probabilities include time zero.
  The mean is the sum of survival probabilities. A Poisson solution gives the
  mean and the uniform target average is independent of the start. With paired
  lengths the numerator is a symmetric quadratic form. Allowing independent
  orientations gives null directions from nonconstant vertex potentials.
- K03, K15 and K17, Section 3. For a connected paired core of minimum degree
  three the negative form on zero-sum directions is the inverse of the
  weighted edge Laplacian. The squared norm is bounded by three times the
  loss, with a sharp example and equality conditions. Unit loads express all
  entries by voltage drops. The diagonal ranges from two to five with exact
  bridge and cubic loop characterizations. The unit-transfer calculation in
  K18 explicitly assumes the mass and distance inequalities.
- K04, K09 and K11, Sections 3, 4 and 6. On a fixed core there is a rational
  simplex optimum. All sufficiently large integer optimizers on a residue
  progression are obtained by translating finitely many offsets. Parity
  bounds the number of optimizers. A minimizer concentrates its excess on
  one coordinate.
- K13 and K14, Sections 2 and 4. Lengths legal for parallel classes can be
  normalized by a permutation. Kernel symmetries preserve the objective and
  its slope. Affine relabelling tests eventually stabilize.
- K19 and K20, Section 4. On a finite connected conductance network with
  positive total load, a complementary pair exists and is unique. The
  strict-violation algorithm for unit total stops in at most k minus one
  steps. Comparison and interpolation are included for affine loads.
- K21, Section 4.1. For real optima under integer coordinate bounds there
  is a sum-preserving floor or ceiling choice. Each integral maximizer is
  within the squared-distance bound obtained from that rounding and the
  one-third curvature inequality. This proof extends the deposit baseline.

The group labels identify topics. Some entries are supporting results.
This scope excludes a full proof of graph compression, the all-rank
enumeration, and the rank-four classification. No registry acceptance is
claimed. OpenAI Codex assisted with the mathematical work, Lean and packaging.
The software is distributed under the MIT license.
