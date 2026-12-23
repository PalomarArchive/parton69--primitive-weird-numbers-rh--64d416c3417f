# Provenance and changes

The source inventory in [sources.json](sources.json) records the SHA-256, imports and line count of each Lean file. All 126 local Lean files are included. The proof imports 122 of these in addition to the solution entry point. The remaining files are the challenge and two independent statement checks.

## Reused code

- [Andrew V. Sutherland, *Schoenfeld's bound for ψ is equivalent to the Riemann hypothesis*](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627). The 13 files under `SchoenfeldRH/` adapt the module layout and imports. The files mark their modifications. [Weighted.lean](SchoenfeldRH/Explicit/Weighted.lean) and [RealFormula.lean](SchoenfeldRH/Explicit/RealFormula.lean) generalize the weighted Perron formula and the smoothed explicit formula to positive real cutoffs. The second derives from `Explicit/Formula.lean`. Sums include integers through the floor of the cutoff, with the endpoint treated explicitly.
- [Alex Kontorovich, Terence Tao and contributors, *Prime Number Theorem and More*](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/a4fb6989b07e9c76b511807ae93e33e25b820e9b). The 61 selected modules under `PrimeNumberTheoremAnd/` match byte for byte the corresponding files in Sutherland's pinned distribution and its upstream checksum list. The original authors' headers are preserved. See [the project licence](PrimeNumberTheoremAnd/LICENSE).
- [The Formal Conjectures Authors, Erdős problem 470](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/470.lean). [PrimitiveWeirdDef.lean](PrimitiveWeirdDef.lean) extracts only the predicate and its documentation. The full upstream file at this revision matches the recorded source digest. The challenge expands the predicate using Mathlib alone. See [the original licence](LICENSE-FormalConjectures).

These upstream sources use Apache 2.0. [LICENSE](LICENSE) and [NOTICE](NOTICE) are preserved from Sutherland's project. The upstream [third-party account](provenance/Sutherland-THIRD_PARTY.md) and [checksum list](provenance/Sutherland-UPSTREAM.md) describe his full distribution. The present selection omits the converse module `PsiBigO.lean` and uses 61 of the 62 modules listed there.

## Local development

The initial proof snapshot of 21 December 2026 used Lean 4.33.1 and [Mathlib at `0df444a360ea`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), the revision cited in the manuscript. Its archive SHA-256 is `4b057cc9882b3864115d2fda579005aece68b8dbb919b66eb3faa0f8e44c5be4`.

The present port uses Lean 4.35.0 and the matching Mathlib release. Lake pins all nine external packages in [lake-manifest.json](lake-manifest.json). The port adds module headers, splits `DeficientEllipticUpper` and `DeficientEllipticClose` at namespace boundaries, exposes definitions needed in public types, and updates imports and proof steps for Mathlib. The prime certificates retain their data. In particular, `Weird470` uses the function versions of the logarithmic derivative rules. [RH470.lean](RH470.lean) proves the claim and [Solution.lean](Solution.lean) presents it for comparison. The port retains the original statement in [Checks/Statement.lean](Checks/Statement.lean).

## Mathematical sources

The primary source is Theorem 1 of *Primitive weird numbers with a prescribed number of distinct prime factors*, by Gianluca Amato, Maximilian F. Hasler, Giuseppe Melfi and Maurizio Parton, Hexagon submission `2612.06524`. See [the review guide](REFEREE.md) for the scope of the correspondence.

The problem goes back to [Benkoski and Erdős (1974)](https://www.renyi.hu/~p_erdos/1974-24.pdf). For the earlier conditional construction see [Melfi (2015)](https://doi.org/10.1016/j.jnt.2014.07.024). The divisor criteria used in [PropagatedGaps.lean](PropagatedGaps.lean) build on Amato, Hasler, Melfi and Parton [2016](https://www.rivmat.unipr.it/fulltext/2016-7-1/pdf/7_Amato.pdf) and [2019](https://doi.org/10.1016/j.jnt.2019.02.027). The analytic background includes [Cully-Hugill and Dudek (2024)](https://doi.org/10.1017/S1446788723000113) and [Chirre and Hagen (2026)](https://doi.org/10.1007/s40993-026-00767-6). The Lean development derives the required estimate from RH.
