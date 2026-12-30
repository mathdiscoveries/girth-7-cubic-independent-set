# `CubicGirth` Module Overview

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization proving unconditional upper bounds on `(1/n) log i(G)` for every nonempty finite simple cubic graph `G` of girth at least 7 (`girthSevenBound`) and girth at least 8 (`girthEightBound`), plus the existence of a simple cubic graph on 30 vertices of girth at least 8 with exactly 476187 independent sets (`tutteCoxeter_exists`). For the Tutte-Coxeter witness, `independentSetCount_tutteCoxeter` proves `independentSetCount CubicGirthWitness.graph = 476187`.

- `Basic.lean`: tactic-free definition `independentSetCount`.
- `Witness.lean`, `TutteCoxeterCount.lean`: 30-vertex Tutte-Coxeter `(3, 8)`-cage, cubic + girth-8 proofs, and pure-kernel exact count `476187`.
- `HardCore.lean`, `LogBounds.lean`: MVT occupancy telescoping and two-sided `atanh` rational log enclosures.
- `Bernstein.lean`, `MassTransport.lean`, `LocalBall.lean`: exact homogeneous integer Bernstein positivity, oriented-edge mass transport, and embedded depth-2 / depth-3 balls.
- `Depth2Head.lean`: self-contained girth-`≥ 6` head bound on `[0, 1/32]`.
- `Depth3Model.lean`, `Girth8Cert.lean`, `Girth8.lean`: unified depth-3 local-view factorization and 56-row, 13-interval proof of `girthEightBound`.
- `Girth7Aut.lean`, `Girth7Tree.lean`, `Girth7Canon.lean`, `Girth7Ind00..15.lean`, `Girth7Induction.lean`: `Aut(T_3)` invariance and inductive coverage of admissible `(F, E)` with `E ⊆ F × F` by 5,195 representatives with `O(1)` refutation witnesses.
- `Girth7Active.lean`, `Girth7Cert.lean`, `Girth7Cert000..127.lean`, `Girth7.lean`: isolated-leaf factorization, 13-interval Bernstein verification across all 5,195 representatives, and proofs of `girthSevenBound` and `tutteCoxeter_exists`.
- `Sanity.lean`, `Verify.lean`: hypothesis-satisfiability / definition tests and full `#print axioms` audit.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
