module

public import CubicGirth.Basic
public import CubicGirth.TutteCoxeterCount

/-!
# The named Tutte-Coxeter graph

`tutteCoxeterGraph` is stated here byte for byte as in `Challenge.lean`. It is
the same graph as the certified witness `CubicGirthWitness.graph`, so the
cubic, girth and exact-count facts transfer to the named graph.
-/

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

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

/-- The exposed `fromRel` adjacency agrees with the witness adjacency lists. -/
theorem tutteCoxeterGraph_eq_witness :
    tutteCoxeterGraph = CubicGirthWitness.graph := by
  ext v w
  revert v w
  decide

/-- Proposition 4 for the named graph: the Tutte-Coxeter graph `tutteCoxeterGraph`
is 3-regular, has girth at least 8, and has exactly `476187` independent sets. -/
theorem tutteCoxeter_count :
    tutteCoxeterGraph.IsRegularOfDegree 3 ∧ 8 ≤ tutteCoxeterGraph.egirth ∧
      independentSetCount tutteCoxeterGraph = 476187 := by
  have key : ∀ (G : SimpleGraph (Fin 30)) [DecidableRel G.Adj],
      G = CubicGirthWitness.graph →
        G.IsRegularOfDegree 3 ∧ 8 ≤ G.egirth ∧
          independentSetCount G = 476187 := by
    intro G _ h
    subst h
    refine ⟨?_, CubicGirthWitness.girthEight, ?_⟩
    · convert CubicGirthWitness.cubic
    · convert independentSetCount_tutteCoxeter
  exact key _ tutteCoxeterGraph_eq_witness

end CubicGirth
