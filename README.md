# Maximizing the Nonbacktracking Kemeny Constant at Fixed Cycle Rank

Jin Xu · [v2 preprint and reproducible computations](https://doi.org/10.5281/zenodo.25661746)

This proof repository covers a portion of the mathematics of the preprint.
See targets.json for the exact comparison targets and their source modules.
Use the pinned Lean toolchain and Lake dependencies. Run lake build to check
both files. Challenge.lean states the problems with the standard placeholders.
Solution.lean supplies their proofs independently. Only the latter is used
as evidence of a proof.

## What the comparison tests

- The main theorem. Every fixed rank at least two has one rational
  leading pair across residue classes. The periodic correction and
  the deficits in any fixed rational window are constant on each
  affine family of lengths. The period is the least positive common
  multiplier clearing the optimal slopes on the leading cores.
- The proof constructs a rounded trial point, takes the finite maximum
  of its losses and checks the stated inequalities for an effective
  cutoff. The box includes all zero-slope, zero-penalty coordinates.
  Necessity and sufficiency are proved separately. The finite lists
  remove duplicate length-preserving isomorphism classes. All sizes
  below the cutoff admit a finite table, even for an empty class.
- The [finite core catalogue](https://github.com/XenoAmess/kemeny-rank-palomar/tree/ec82e488b12d59c14a815907276bf1a2ab4a9223)
  and the [graph correspondence](https://github.com/XenoAmess/kemeny-rank-palomar/tree/88963b93d4e3de63bc039cf82df306cfbbff386d)
  provide the graph-level interpretation. The proof uses mathematical
  existence and finite bounds. There is no runtime guarantee.

The numerical rank-four classification is outside this comparison.
No registry acceptance is claimed. OpenAI Codex assisted with the
mathematical work, Lean and packaging. The software is distributed under
the MIT license.
