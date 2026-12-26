# Maximizing the Nonbacktracking Kemeny Constant at Fixed Cycle Rank

Jin Xu · [v2 preprint and reproducible computations](https://doi.org/10.5281/zenodo.25661746)

This proof repository covers a portion of the mathematics of the preprint.
See targets.json for the exact comparison targets and their source modules.
Use the pinned Lean toolchain and Lake dependencies. Run lake build to check
both files. Challenge.lean states the problems with the standard placeholders.
Solution.lean supplies their proofs independently. Only the latter is used
as evidence of a proof.

## What the comparison tests

- Section 2. For every fixed rank at least two a finite collection of
  labelled cores suffices. Labels may repeat a graph. Rank, the class of
  graphs being compared, and the set of attainable scores agree exactly.
  Each parallel class has one designated representative. A permutation
  of such a class lifts to an isomorphism by choosing orientations.
- The minimum theorem. For any size it suffices to test one vector per
  marked core edge. For large sizes the exact minimum of the numerator
  is a single rational quadratic with leading coefficient two. Every
  minimizing graph belongs to the fixed list of rays on bridge markings.
  A two-vertex construction supplies a bridge at every rank. When the
  long edge is unique, comparing these rays reduces to marked isomorphism.
- The proof works with oriented edges, positive integer lengths, and the
  first-hit definition. The numerator equals twice the edge count times
  the sum of Kemeny's constant and one half. See the earlier
  [graph correspondence](https://github.com/XenoAmess/kemeny-rank-palomar/tree/88963b93d4e3de63bc039cf82df306cfbbff386d)
  and [first-hit comparison](https://github.com/XenoAmess/kemeny-rank-palomar/tree/87b30d2728a63b14cb7d37f564b8c6b7d4eaa342).

The numerical rank-four classification is outside this comparison.
No registry acceptance is claimed. OpenAI Codex assisted with the
mathematical work, Lean and packaging. The software is distributed under
the MIT license.
