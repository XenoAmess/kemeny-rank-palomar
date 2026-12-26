# Maximizing the Nonbacktracking Kemeny Constant at Fixed Cycle Rank

Jin Xu · [v2 preprint and reproducible computations](https://doi.org/10.5281/zenodo.25661746)

This proof repository covers a portion of the mathematics of the preprint.
See targets.json for the exact comparison targets and their source modules.
Use the pinned Lean toolchain and Lake dependencies. Run lake build to check
both files. Challenge.lean states the problems with the standard placeholders.
Solution.lean supplies their proofs independently. Only the latter is used
as evidence of a proof.

## What the comparison tests

- K18 in Sections 2 and 3. Every maximizing connected simple graph of
  minimum degree two has depth zero on each bridge of its core. The
  comparison uses all connected simple graphs with the same numbers of
  vertices and edges. Depth counts internal vertices. The statement
  concerns every feasible size, including the smallest sizes.
- The graph functional is defined by first-hit survival probabilities.
  Its value agrees with the expanded-chain formula after any permitted
  orientation and relabelling. An admissible change on a core yields a
  graph of the correct order and size. The cut excludes loops and parallel
  copies of the donor. All other lengths may be held above their original
  values for the comparison.
- See the [fixed-core proof](https://github.com/XenoAmess/kemeny-rank-palomar/tree/30df8e33a662133bca3c771ba620190d82f19066)
  and the [graph correspondence](https://github.com/XenoAmess/kemeny-rank-palomar/tree/88963b93d4e3de63bc039cf82df306cfbbff386d).
  Both sets of dependencies are included in the solution.

This comparison does not cover the numerical rank-four tables.
No registry acceptance is claimed. OpenAI Codex assisted with the
mathematical work, Lean and packaging. The software is distributed under
the MIT license.
