# Maximizing the Nonbacktracking Kemeny Constant at Fixed Cycle Rank

Jin Xu · [v2 preprint and reproducible computations](https://doi.org/10.5281/zenodo.25661746)

This proof repository covers a portion of the mathematics of the preprint.
See targets.json for the exact comparison targets and their source modules.
Use the pinned Lean toolchain and Lake dependencies. Run lake build to check
both files. Challenge.lean states the problems with the standard placeholders.
Solution.lean supplies their proofs independently. Only the latter is used
as evidence of a proof.

## What the comparison tests

The proof realizes 111 distinct rank-four core classes. It sums the
squares of one-step plus four-step ordinary return counts over dart
tails. This separates the listed rows without an isomorphism search.
Exhaustion of all core classes is a separate upper-bound problem.

No registry acceptance is claimed. OpenAI Codex assisted with the
mathematical work, Lean and packaging. The software is distributed under
the MIT license.
