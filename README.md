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

The formalization proves all 4 compared main theorems (`girthSevenBound`, `girthEightBound`, the Tutte-Coxeter witness certification `tutteCoxeter_exists`, and `tutteCoxeter_count`, which states the count for the exposed graph `tutteCoxeterGraph` given by LCF notation `[-13, -9, 7, -7, 9, 13]^5`) completely inside the Lean 4 kernel (`0 sorry` in `Solution.lean` and the audited library, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` intentionally holds the 4 Palomar Comparator specification `sorry` placeholders):

1. **Hard-core occupancy MVT telescoping (`HardCore.lean`, `LogBounds.lean`):** Reduces `(1/n) log i(G)` to piecewise polynomial upper bounds on the hard-core occupancy fraction over `[0, 1/32]` and 13 subintervals covering `[1/32, 1]`, with exact two-sided `atanh` rational log enclosures and no measure-theoretic integration.
2. **Self-contained depth-2 head (`LocalBall.lean`, `MassTransport.lean`, `Bernstein.lean`, `Depth2Head.lean`):** Bounds `(1/n) log P_G(1/32)` directly for all cubic graphs of girth at least 6 via oriented-edge mass transport over the 10 depth-2 local views and an exact degree-12 homogeneous integer Bernstein check.
3. **Girth-8 depth-3 bound (`Depth3Model.lean`, `Girth8Cert.lean`, `Girth8Slice0..3.lean`, `Girth8.lean`):** Factors the 22-vertex depth-3 ball into 56 canonical branch triples and checks all 13 degree-4/degree-2 polynomial dual intervals via exact homogeneous integer Bernstein certificates.
4. **Girth-7 depth-3 bound (`Girth7Aut.lean`, `Girth7Tree.lean`, `Girth7Canon.lean`, `Girth7Ind00..15.lean`, `Girth7Induction.lean`, `Girth7Active.lean`, `Girth7Cert.lean`, `Girth7Cert000..127.lean`, `Girth7.lean`):** Proves `Aut(T_3)` invariance (order 3,072), classifies every admissible girth-7 leaf configuration `(F, E)` into 5,195 canonical orbits by induction on `|E|` with explicit `O(1)` refutation witnesses, factors isolated leaves analytically, and verifies all 5,195 orbits across all 13 Bernstein intervals in pure kernel.

## Prior Work and Antecedents

This formalization advances the quantitative upper bound on independent sets in cubic graphs of girth at least 7 toward Conjecture 1 of Perarnau and Perkins, building on the local-occupancy linear-programming method:

- **Guillem Perarnau and Will Perkins**, *"Counting independent sets in cubic graphs of given girth"* (`doi:10.1016/j.jctb.2018.04.009`, J. Combin. Theory Ser. B 133 (2018), 211-242; `arXiv:1611.01474`) — Establishes the local-occupancy framework, proves the exact Heawood bound for every cubic graph of girth at least 5 (Theorem 5 and Corollary 6), and states Conjecture 1 for the Tutte-Coxeter `(3, 8)`-cage.
- **Stijn Cambie and Jorik Jooken**, *"Counterexamples to conjectures on the occupancy fraction of graphs"* (`doi:10.1090/mcom/4121`, Math. Comp. 95(360) (2025), 2091-2102; `arXiv:2311.05542`) — Refutes Conjectures 2-5 of Perarnau and Perkins while noting that Conjecture 1 appears to remain true.
- **Ewan Davies, Matthew Jenssen, Will Perkins, and Barnaby Roberts**, *"Independent sets, matchings, and occupancy fractions"* (`doi:10.1112/jlms.12056`, J. London Math. Soc. 96(1) (2017), 47-66; `arXiv:1508.04675`) — Introduces the occupancy-fraction linear-programming method for regular graphs across fugacities.
- **Jeff Kahn**, *"An entropy approach to the hard-core model on bipartite graphs"* (`doi:10.1017/S0963548301004631`, Combin. Probab. Comput. 10(3) (2001), 219-237) — Establishes the extremal independent-set bound for bipartite `d`-regular graphs via entropy.
- **Yufei Zhao**, *"The number of independent sets in a regular graph"* (`doi:10.1017/S0963548309990538`, Combin. Probab. Comput. 19(2) (2010), 315-320; `arXiv:0909.3354`) — Proves the extremal `K_{d,d}` independent-set bound for all `d`-regular graphs (historical background beyond the bipartite case).
- **W. T. Tutte**, *"A family of cubical graphs"* (`doi:10.1017/S0305004100023720`, Math. Proc. Cambridge Philos. Soc. 43(4) (1947), 459-474) — Introduces the 30-vertex Tutte-Coxeter `(3, 8)`-cage `H_{3,8}`.

Perarnau and Perkins's Conjecture 1 (zero residual above `(1/30) log 476187`) remains open.
- **Yufei Zhao**, *"Extremal regular graphs: independent sets and graph homomorphisms"* (`https://doi.org/10.4169/amer.math.monthly.124.9.827`, Amer. Math. Monthly 124 (2017), no. 9, 827; arXiv:1610.09210) — Survey of the extremal problem for regular graphs. Its section on girth records the results of Perarnau and Perkins for cubic graphs and no bound at girth 7. Section 9.5 of the arXiv version read.
- **Péter Csikvári**, *"Extremal regular graphs: the case of the infinite regular tree"* (`https://arxiv.org/abs/1612.01295`, arXiv:1612.01295 (2016)) — The closing section, after citing the two girth results of Perarnau and Perkins, says that the author "would not be surprised" if the Tutte-Coxeter graph were the maximizer of the number of independent sets at girth at least 7. This is the extremal graph of the conjecture that this package approaches; no bound at girth 7 is proved there. Closing section read.
- **Ewan Davies, Matthew Jenssen, Will Perkins, and Barnaby Roberts**, *"Tight bounds on the coefficients of partition functions via stability"* (`https://doi.org/10.1016/j.jcta.2018.06.005`, J. Combin. Theory Ser. A (2018); arXiv:1704.07784) — Proves stability of the Heawood occupancy bound for cubic graphs of girth at least 5 (Proposition 20) and tight bounds on the number of independent sets of a given size there. Nothing is stated at girth 7. Passages on girth read.
- **Ewan Davies, Matthew Jenssen, and Will Perkins**, *"A proof of the Upper Matching Conjecture for large graphs"* (`https://arxiv.org/abs/2004.06695`, J. Combin. Theory Ser. B (2021); arXiv:2004.06695) — Gives evidence toward the same conjecture: by cluster expansion, Moore graphs of even girth maximize the number of independent sets of size k <= eps n (Theorem 7). The constant eps is not explicit, and the total count is not bounded. Sections 1, 2 and 6 read.
- **Antar Bandyopadhyay and David Gamarnik**, *"Counting without sampling. New algorithms for enumeration problems using statistical physics"* (`https://arxiv.org/abs/math/0510471`, arXiv:math/0510471 (2005)) — Determines the growth rate of the number of independent sets in regular graphs as the girth grows without bound (about 1.545^n for cubic graphs, Theorem 3). It is an asymptotic limit, not an extremal bound at a fixed girth such as 7. Abstract, introduction and Theorem 3 read.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
