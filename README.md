# Maximizing the Nonbacktracking Kemeny Constant at Fixed Cycle Rank

Jin Xu · [v2 preprint and reproducible computations](https://doi.org/10.5281/zenodo.25661746)

This proof repository covers a portion of the mathematics of the preprint.
See targets.json for the exact comparison targets and their source modules.
Use the pinned Lean toolchain and Lake dependencies. Run lake build to check
both files. Challenge.lean states the problems with the standard placeholders.
Solution.lean supplies their proofs independently. Only the latter is used
as evidence of a proof.

## What the comparison tests

For each surviving matrix the targets include the translated quadratic
identity, the cost of deviating from inactive baselines, the exact
residual polynomial, attainable integer bounds and equality orbits.
They also include all candidate switches, the 525 and 526 exceptions
and exclusion of every other row.

No registry acceptance is claimed. OpenAI Codex assisted with the
mathematical work, Lean and packaging. The software is distributed under
the MIT license.
