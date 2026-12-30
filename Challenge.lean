module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Palomar Challenge: Independent-Set Bounds for Cubic Graphs of Girth at Least 7 and 8

Standalone Palomar Comparator specification (`comparator.json`) for `CubicGirth`.
Exposes the tactic-free definitions `independentSetCount` and
`tutteCoxeterGraph` and all four compared main theorem statements
(`girthSevenBound`, `girthEightBound`, `tutteCoxeter_exists`,
`tutteCoxeter_count`) with `sorry` proofs; `Solution.lean` re-exports the
complete pure-kernel proofs from `CubicGirth`.
Generated and checked by AI systems.
-/

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

/-- Every independent vertex subset counts once, including the empty set. -/
def independentSetCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter (fun s : Finset (Fin n) => G.IsIndepSet s)).card

/-- The Tutte-Coxeter graph (the `(3, 8)`-cage) on `Fin 30`: the 30-cycle
`0 - 1 - ... - 29 - 0` plus the chords of the LCF notation
`[-13, -9, 7, -7, 9, 13]^5`, so vertex `v` is also joined to `v + s (mod 30)`,
where `s` is entry `v mod 6` of that list. Row `v` lists the three
neighbours of `v` in increasing order; `SimpleGraph.fromRel` symmetrizes the
relation and drops loops. Reducible so that Mathlib's
`DecidableRel (SimpleGraph.fromRel r).Adj` instance applies to it. -/
abbrev tutteCoxeterGraph : SimpleGraph (Fin 30) :=
  SimpleGraph.fromRel fun v w => w ∈ (match v.val with
    | 0 => [1, 17, 29]
    | 1 => [0, 2, 22]
    | 2 => [1, 3, 9]
    | 3 => [2, 4, 26]
    | 4 => [3, 5, 13]
    | 5 => [4, 6, 18]
    | 6 => [5, 7, 23]
    | 7 => [6, 8, 28]
    | 8 => [7, 9, 15]
    | 9 => [2, 8, 10]
    | 10 => [9, 11, 19]
    | 11 => [10, 12, 24]
    | 12 => [11, 13, 29]
    | 13 => [4, 12, 14]
    | 14 => [13, 15, 21]
    | 15 => [8, 14, 16]
    | 16 => [15, 17, 25]
    | 17 => [0, 16, 18]
    | 18 => [5, 17, 19]
    | 19 => [10, 18, 20]
    | 20 => [19, 21, 27]
    | 21 => [14, 20, 22]
    | 22 => [1, 21, 23]
    | 23 => [6, 22, 24]
    | 24 => [11, 23, 25]
    | 25 => [16, 24, 26]
    | 26 => [3, 25, 27]
    | 27 => [20, 26, 28]
    | 28 => [7, 27, 29]
    | 29 => [0, 12, 28]
    | _ => [] : List (Fin 30))

/-- Theorem 2: every nonempty finite cubic graph of girth at least 7 satisfies
`(1/n) log i(G) ≤ (1/30) log 476187 + 0.000008586237239455637230`. -/
theorem girthSevenBound (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.IsRegularOfDegree 3) (hg : 7 ≤ G.egirth) :
    Real.log (independentSetCount G) / n ≤
      Real.log 476187 / 30 + 0.000008586237239455637230 := by
  sorry

/-- Theorem 3: every nonempty finite cubic graph of girth at least 8 satisfies
`(1/n) log i(G) ≤ (1/30) log 476187 + 0.000008404413609419833539`. -/
theorem girthEightBound (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.IsRegularOfDegree 3) (hg : 8 ≤ G.egirth) :
    Real.log (independentSetCount G) / n ≤
      Real.log 476187 / 30 + 0.000008404413609419833539 := by
  sorry

/-- Proposition 4 (Tutte-Coxeter witness certification), existence form: there exists a
finite simple 3-regular graph on 30 vertices of girth at least 8 with exact independent-set
count `476187`. This compared statement asserts only the existence of such a graph; the
named graph `tutteCoxeterGraph` is pinned in `tutteCoxeter_count`. -/
theorem tutteCoxeter_exists :
    ∃ G : SimpleGraph (Fin 30), ∃ (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ 8 ≤ G.egirth ∧ independentSetCount G = 476187 := by
  sorry

/-- Proposition 4 for the named graph: the Tutte-Coxeter graph `tutteCoxeterGraph`
is 3-regular, has girth at least 8, and has exactly `476187` independent sets. -/
theorem tutteCoxeter_count :
    tutteCoxeterGraph.IsRegularOfDegree 3 ∧ 8 ≤ tutteCoxeterGraph.egirth ∧
      independentSetCount tutteCoxeterGraph = 476187 := by
  sorry

end CubicGirth
