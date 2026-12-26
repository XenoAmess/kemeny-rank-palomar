# Maximizing the Nonbacktracking Kemeny Constant at Fixed Cycle Rank

Jin Xu · [v2 preprint and reproducible computations](https://doi.org/10.5281/zenodo.25661746)

This proof repository covers a portion of the mathematics of the preprint.
See targets.json for the exact comparison targets and their source modules.
Use the pinned Lean toolchain and Lake dependencies. Run lake build to check
both files. Challenge.lean states the problems with the standard placeholders.
Solution.lean supplies their proofs independently. Only the latter is used
as evidence of a proof.

## What the comparison tests

- K01 in Section 2. Following the unique continuation through degree-two
  vertices partitions the original darts into oriented strands. Reversing
  a strand has no fixed point. Degree counts give the rank bounds.
  Each strand of length L is indexed by positions 0 through L - 1.
  Internally the depth parameter is L - 1.
- The compressed multigraph retains branch labels. Only incident labels
  represent vertices. A dart bijection preserves the underlying graphs
  when it commutes with reversal and preserves and reflects equality of
  tails. Such isomorphisms correspond to isomorphisms of the length data,
  with no restrictions on permutations of parallel edges.
- Subdivision uses disjoint internal vertices. Both round trips, the
  criterion for simplicity, and the order and size relations are checked.
  The nonbacktracking transition matrix agrees entry by entry with the
  expanded chain. Pairing the two directions yields undirected lengths.

[First comparison](https://github.com/XenoAmess/kemeny-rank-palomar/tree/e392e70732981150127843d7ae53d07384adc40a)
and [second comparison](https://github.com/XenoAmess/kemeny-rank-palomar/tree/30df8e33a662133bca3c771ba620190d82f19066)
contain earlier results. The first includes normalization of parallel
classes. Numerical classification and optimization across all cores lie
outside the present comparison. No registry acceptance is claimed.
OpenAI Codex assisted with the mathematical work, Lean and packaging.
The software is distributed under the MIT license.
