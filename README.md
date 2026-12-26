# Maximizing the Nonbacktracking Kemeny Constant at Fixed Cycle Rank

Jin Xu · [v2 preprint and reproducible computations](https://doi.org/10.5281/zenodo.25661746)

This proof repository covers a portion of the mathematics of the preprint.
See targets.json for the exact comparison targets and their source modules.
Use the pinned Lean toolchain and Lake dependencies. Run lake build to check
both files. Challenge.lean states the problems with the standard placeholders.
Solution.lean supplies their proofs independently. Only the latter is used
as evidence of a proof.

## What the comparison tests

- K16, Section 3. On the incident vertex set, grounding any vertex gives a
  unique inverse with zero reference row and column. Its weighted endpoint
  combinations, plus a diagonal contribution, give all edge resistances.
  Formula (7) uses both incidences of a loop. The entry cost theorem counts
  at most 307 field operations after degrees and inverse entries are supplied.
- K18, Sections 2 and 3. The two sides of a bridge in a connected paired
  dart core of minimum degree three are nonempty. A unit injection on the
  lighter side gives a positive drop and vanishes beyond the bridge node
  in the grounded gauge. Every maximizing integral length on this fixed
  core assigns length one to a bridge whose lower bound is one. This also
  holds for the target average on the corresponding expanded chain.
- K19 and K20, Section 4. The edge Laplacian determines a connected
  nonnegative conductance system. The complementary equations are equivalent
  to optimality, including the endpoint. Each positive step is a principal
  solve up to the first free zero. Pinned sets grow, the paths have at most
  k pieces, and at most k minus one proper enlargements are needed in total.
  Coefficients and event times can be computed in the rationals for
  rational input, then used for every real parameter.
- K02, K03, K15 and K17 supply dependencies on the dart kernel, the inverse
  identity, curvature and diagonal values. K21 includes the scaling of the
  translated simplex at fixed size. See the [first comparison](https://github.com/XenoAmess/kemeny-rank-palomar/tree/e392e70732981150127843d7ae53d07384adc40a)
  for the full earlier target list.

The group labels identify topics. Some entries are supporting results.
This scope excludes a full proof of graph compression, the all-rank
enumeration, and the rank-four classification. No registry acceptance is
claimed. OpenAI Codex assisted with the mathematical work, Lean and packaging.
The software is distributed under the MIT license.
