# Independent-Set Free-Energy Bounds for Cubic Graphs of Girth at Least 7 and 8

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/girth-7-cubic-independent-set
- **Repository:** https://github.com/mathdiscoveries/girth-7-cubic-independent-set
- **License:** Apache-2.0

## Build and Check

`lake build` builds the default targets (`CubicGirth`, `Challenge`, and `Solution`). To run the full advertised test and axiom audit suite (`Sanity.lean` and `Verify.lean`), also run the explicit module build and check commands below:

```bash
lake build
lake build CubicGirth.Sanity CubicGirth.Verify
lake env lean CubicGirth/Verify.lean
```

## Proof Architecture

The formalization proves all 4 compared Lean theorems covering the paper's 3 main results (`girthSevenBound`, `girthEightBound`, and Proposition 4 in two forms: `tutteCoxeter_exists` and `tutteCoxeter_count`, which states the count for the exposed graph `tutteCoxeterGraph` given by LCF notation `[-13, -9, 7, -7, 9, 13]^5`) completely inside the Lean 4 kernel (`0 sorry` in `Solution.lean` and the audited library, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` intentionally holds the 4 Palomar Comparator specification `sorry` placeholders):

1. **Hard-core occupancy MVT telescoping (`HardCore.lean`, `LogBounds.lean`):** Reduces `(1/n) log i(G)` to piecewise polynomial upper bounds on the hard-core occupancy fraction over `[0, 1/32]` and 13 subintervals covering `[1/32, 1]`, with exact two-sided `atanh` rational log enclosures and no measure-theoretic integration.
2. **Self-contained depth-2 head (`LocalBall.lean`, `MassTransport.lean`, `Bernstein.lean`, `Depth2Head.lean`):** Bounds `(1/n) log P_G(1/32)` directly for all nonempty finite simple cubic graphs of girth at least 6 via oriented-edge mass transport over all 27 ordered triples of available leaf counts (10 local views up to branch permutation) and an exact degree-12 homogeneous integer Bernstein check.
3. **Girth-8 depth-3 bound (`Depth3Model.lean`, `Girth8Cert.lean`, `Girth8Slice0..3.lean`, `Girth8.lean`):** Factors the 22-vertex depth-3 ball into 56 canonical branch triples and checks all 13 degree-4/degree-2 polynomial dual intervals via exact homogeneous integer Bernstein certificates.
4. **Girth-7 depth-3 bound (`Girth7Aut.lean`, `Girth7Tree.lean`, `Girth7Canon.lean`, `Girth7Ind00..15.lean`, `Girth7Induction.lean`, `Girth7Active.lean`, `Girth7Cert.lean`, `Girth7Cert000..127.lean`, `Girth7.lean`):** Proves `Aut(T_3)` invariance (order 3,072), maps each admissible girth-7 leaf configuration `(F, E)` with `E ⊆ F × F` to one of 5,195 tabulated representatives by induction on `|E|` with explicit `O(1)` refutation witnesses, factors isolated leaves analytically, and verifies all 5,195 representatives across all 13 Bernstein intervals in pure kernel.

## Prior Work and Antecedents

This formalization advances the quantitative upper bound on independent sets in cubic graphs of girth at least 7 toward Conjecture 1 of Perarnau and Perkins, building on the local-occupancy linear-programming method:

- **Guillem Perarnau and Will Perkins**, *"Counting independent sets in cubic graphs of given girth"* (`doi:10.1016/j.jctb.2018.04.009`, J. Combin. Theory Ser. B 133 (2018), 211-242; `arXiv:1611.01474`) — Establishes the local-occupancy framework, proves the exact Heawood bound for every cubic graph of girth at least 5 (Theorem 5 and Corollary 6), and states Conjecture 1 for the Tutte-Coxeter `(3, 8)`-cage.
- **Stijn Cambie and Jorik Jooken**, *"Counterexamples to conjectures on the occupancy fraction of graphs"* (`doi:10.1090/mcom/4121`, Math. Comp. 95(360) (2026), 2091-2102, published online 2025; `arXiv:2311.05542`) — Refutes Conjectures 2-5 of Perarnau and Perkins while noting that Conjecture 1 appears to remain true.
- **Ewan Davies, Matthew Jenssen, Will Perkins, and Barnaby Roberts**, *"Independent sets, matchings, and occupancy fractions"* (`doi:10.1112/jlms.12056`, J. London Math. Soc. 96(1) (2017), 47-66; `arXiv:1508.04675`) — Introduces the occupancy-fraction linear-programming method for regular graphs across fugacities.
- **Jeff Kahn**, *"An entropy approach to the hard-core model on bipartite graphs"* (`doi:10.1017/S0963548301004631`, Combin. Probab. Comput. 10(3) (2001), 219-237) — Establishes the extremal independent-set bound for bipartite `d`-regular graphs with `d >= 1` via entropy.
- **Yufei Zhao**, *"The number of independent sets in a regular graph"* (`doi:10.1017/S0963548309990538`, Combin. Probab. Comput. 19(2) (2010), 315-320; `arXiv:0909.3354`) — Proves the extremal `K_{d,d}` independent-set bound for all `d`-regular graphs with `d >= 1` (historical background beyond the bipartite case).
- **W. T. Tutte**, *"A family of cubical graphs"* (`doi:10.1017/S0305004100023720`, Math. Proc. Cambridge Philos. Soc. 43(4) (1947), 459-474) — Introduces the 30-vertex Tutte-Coxeter `(3, 8)`-cage `H_{3,8}`.
- **Péter Csikvári**, *"Extremal regular graphs: the case of the infinite regular tree"* (`https://arxiv.org/abs/1612.01295`, arXiv:1612.01295 (2016)) — The closing section, after citing the two girth results of Perarnau and Perkins, says that the author "would not be surprised" if the Tutte-Coxeter graph were the maximizer of the number of independent sets at girth at least 7. This is the extremal graph of the conjecture that this package approaches; no bound at girth 7 is proved there. Closing section read.
- **Ewan Davies, Matthew Jenssen, Will Perkins, and Barnaby Roberts**, *"Tight bounds on the coefficients of partition functions via stability"* (`https://doi.org/10.1016/j.jcta.2018.06.005`, J. Combin. Theory Ser. A 160 (2018), 1-30; arXiv:1704.07784) — Proves stability of the Heawood occupancy bound for cubic graphs of girth at least 5 (Proposition 20) and, for every ε > 0, tight bounds for sizes k > εn when n is sufficiently large depending on ε and divisible by 14 (Theorem 7). Nothing is stated at girth 7. Passages on girth read.
- **Ewan Davies, Matthew Jenssen, and Will Perkins**, *"A proof of the Upper Matching Conjecture for large graphs"* (`https://arxiv.org/abs/2004.06695`, J. Combin. Theory Ser. B 151 (2021), 393-416; arXiv:2004.06695) — Gives conditional small-size evidence via cluster expansion: for even g >= 4 and d >= 2, if a strictly (d, g)-optimal d-regular graph H exists, then there is eps > 0 such that, among d-regular graphs of girth at least g - 1 on n vertices with |H| dividing n, disjoint copies of H maximize the number of independent sets of every size k <= eps n (Theorem 7). The constant eps is not explicit, and the total count is not bounded. Sections 1, 2 and 6 read.
- **Yufei Zhao**, *"Extremal regular graphs: independent sets and graph homomorphisms"* (`https://doi.org/10.4169/amer.math.monthly.124.9.827`, Amer. Math. Monthly 124 (2017), no. 9, 827-843; arXiv:1610.09210) — Survey of the extremal problem for regular graphs. Its section on girth records the results of Perarnau and Perkins for cubic graphs and no bound at girth 7. Section 9.5 of the arXiv version read.
- **Antar Bandyopadhyay and David Gamarnik**, *"Counting without sampling. New algorithms for enumeration problems using statistical physics"* (`https://arxiv.org/abs/math/0510471`, arXiv:math/0510471 (2005)) — Determines the limiting growth rate of the number of independent sets in r-regular graphs of degree r = 2, 3, 4 and 5 as the girth grows without bound (about 1.545^n for cubic graphs, Theorem 3). It is an asymptotic limit, not an extremal bound at a fixed girth such as 7. Abstract, introduction and Theorem 3 read.

- **J. Nasser**, *"Two Moore graphs with different numbers of independent sets"* (`doi:10.5281/zenodo.25050808`, December 10, 2026, unrefereed) — Contradicts the general even-girth form of Perarnau and Perkins's Conjecture 1 by showing two `(10, 6)`-Moore graphs on 182 vertices have independent-set counts differing modulo 13 (not independently verified here).
- **P. Graham**, *"Maximizing the hard-core occupancy fraction of cubic graphs of girth at least seven up to activity one"* (`https://hexagonmath.org/abs/2612.03373`, `doi:10.5281/zenodo.25322442`, December 17, 2026, unrefereed) — Builds on this package's depth-3 side types and 5,195 orbits to announce a proof of the `(3, 8)` case of Conjecture 1 (its Corollary 2), which would give both bounds of this package with zero residual above `(1/30) log 476187`; it credits this package's approximate bound; by its own description, Lean checks the assembly taking graph geometry as a hypothesis, Python certifies the finite inequalities, and the geometry and last integration step are proved by hand (not independently verified here).

This package's unconditional Lean bounds do not prove the `(3, 8)` case of Perarnau and Perkins's Conjecture 1; see Nasser (2026) and Graham (2026) above for unrefereed preprints addressing the general and `(3, 8)` cases.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
