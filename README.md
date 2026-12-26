# Maximizing the Nonbacktracking Kemeny Constant at Fixed Cycle Rank

Jin Xu · [v2 preprint and reproducible computations](https://doi.org/10.5281/zenodo.25661746)

This proof repository covers a portion of the mathematics of the preprint.
See targets.json for the exact comparison targets and their source modules.
Use the pinned Lean toolchain and Lake dependencies. Run lake build to check
both files. Challenge.lean states the problems with the standard placeholders.
Solution.lean supplies their proofs independently. Only the latter is used
as evidence of a proof.

## What the comparison tests

- Sections 5 to 7. The theorem checked supplies integer witnesses for
  each of the listed 111 directed endpoint arrays, with 804 edge
  positions. Each witness satisfies the coefficient, support and finite
  optimization tests. The comparison names the actual arrays and uses
  proof terms for the existential witnesses. Arithmetic is evaluated
  by the Lean kernel.
- The matrix interpretation proves the claimed inverse and all
  quadratic entries for a connected input graph. It tracks the shift
  and scaling used to keep the certificate arithmetic nonnegative.
- For every successfully checked connected input, the support test
  gives a continuous optimum and an upper bound. Both branches of
  the small-size maximum test retain all equality cases. The minimum
  tests cover all marked positions and the unbounded range from 18.
- These are row-wise results. This comparison leaves open the proof
  that the list is exhaustive up to graph isomorphism, the orbit
  analysis and the remaining rank-four optimization arguments.
  The [fixed-rank results](https://github.com/XenoAmess/kemeny-rank-palomar/tree/5edceb164eb62bdb1d7d71737b98abd6821b41cb)
  were checked separately.

No registry acceptance is claimed. OpenAI Codex assisted with the
mathematical work, Lean and packaging. The software is distributed under
the MIT license.
