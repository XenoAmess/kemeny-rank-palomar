# Maximizing the Nonbacktracking Kemeny Constant at Fixed Cycle Rank

Jin Xu · [v2 preprint and reproducible computations](https://doi.org/10.5281/zenodo.25661746)

This checkout contains the numerical certificates in part 15 of the proof series.
See targets.json for the exact comparison targets and their source modules.
Use the pinned Lean toolchain and Lake dependencies. Run lake build to check
both files. Challenge.lean states the problems with the standard placeholders.
Solution.lean supplies their proofs independently. Only the latter is used
as evidence of a proof.

## Proofs for the v2 preprint

Each row points to a self-contained proof tree. Check out the exact commit
of the part of interest and run `lake build` at its root. The Lean names
in `targets.json` refer to the declarations in `Solution.lean`. Comparison
targets can overlap because the proofs share prerequisites.

| Part | Proof tree | Scope | Complete workflow |
|---|---|---|---|
| 1 | [e392e70](https://github.com/XenoAmess/kemeny-rank-palomar/tree/e392e70732981150127843d7ae53d07384adc40a) | Hitting times, curvature, resistance identities, fixed-core analysis and active sets | [run 51976199954](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51976199954) |
| 2 | [30df8e3](https://github.com/XenoAmess/kemeny-rank-palomar/tree/30df8e33a662133bca3c771ba620190d82f19066) | Grounded inverse, rational path and graph transfer preliminaries | [run 51978202956](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51978202956) |
| 3 | [88963b9](https://github.com/XenoAmess/kemeny-rank-palomar/tree/88963b93d4e3de63bc039cf82df306cfbbff386d) | Suppression, pairing, admissible subdivisions and graph recovery | [run 51980880818](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51980880818) |
| 4 | [87b30d2](https://github.com/XenoAmess/kemeny-rank-palomar/tree/87b30d2728a63b14cb7d37f564b8c6b7d4eaa342) | Bridges in every maximizing graph | [run 51982002347](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51982002347) |
| 5 | [ec82e48](https://github.com/XenoAmess/kemeny-rank-palomar/tree/ec82e488b12d59c14a815907276bf1a2ab4a9223) | All-rank minimum and the eventual polynomials | [run 51983309474](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51983309474) |
| 6 | [5edceb1](https://github.com/XenoAmess/kemeny-rank-palomar/tree/5edceb164eb62bdb1d7d71737b98abd6821b41cb) | All-rank maximum, fixed-deficit windows and isomorphism classes | [run 51984897689](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51984897689) |
| 7 | [56ef83b](https://github.com/XenoAmess/kemeny-rank-palomar/tree/56ef83b4d8fbce65551b78120769c350b176b079) | Rank-four matrices, support, short tables and marked rays | [run 51986871855](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51986871855) |
| 8 | [925278e](https://github.com/XenoAmess/kemeny-rank-palomar/tree/925278e813ad9a6dff1c215d4e003a12569241b2) | Active-set histogram and path lengths for the 111 cores | [run 51988475091](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51988475091) |
| 9 | [588d857](https://github.com/XenoAmess/kemeny-rank-palomar/tree/588d857d00b0e95d4478d1df51ac2f12ddc2cdad) | Pairwise separation of the 111 core types | [run 51990568861](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51990568861) |
| 10 | [32ccdf9](https://github.com/XenoAmess/kemeny-rank-palomar/tree/32ccdf9ede98d9c0a57f0feaf3a6526c152bee18) | Exhaustion by degree profiles and multiplicity arrays | [run 51992342280](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51992342280) |
| 11 | [b374a7b](https://github.com/XenoAmess/kemeny-rank-palomar/tree/b374a7b9ba758a6fab89b7f216d608cb2679b0ad) | Transfer between the certified rows and the original graphs | [run 51993942377](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51993942377) |
| 12 | [1a55056](https://github.com/XenoAmess/kemeny-rank-palomar/tree/1a55056078d420aa39c110715c9e14af47b5a88e) | Short maxima and the complete minimum at rank four | [run 51996208362](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51996208362) |
| 13 | [182e0c6](https://github.com/XenoAmess/kemeny-rank-palomar/tree/182e0c6a49dfa677a585ba21452de8551b20919f) | Stationary identities, integer loss, orbits and comparisons | [run 51997529946](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51997529946) |
| 14 | [f690353](https://github.com/XenoAmess/kemeny-rank-palomar/tree/f69035395298173f7fd098d682363e531bec2db7) | Rank-four maximizing graphs, switch sizes and number of classes | [run 51999580638](https://github.com/XenoAmess/kemeny-rank-palomar/actions/runs/51999580638) |
| 15 | [This tree](Solution.lean) | Numerical cutoff certificates and independent enumeration counts | [Workflow history](https://github.com/XenoAmess/kemeny-rank-palomar/actions) |

## What the comparison tests

The table targets check the printed values of K, eight counts of length
vectors, the vertex distribution, the pairing recurrence and the sums
with automorphism factors. The cutoff targets quantify over every core
code at the specified rank and verify all input matrices, the support
and seed tests, rounding radius and competitor inequalities.

No registry acceptance is claimed. OpenAI Codex assisted with the
mathematical work, Lean and packaging. The software is distributed under
the MIT license.
