module

public import CubicGirth
public import CubicGirth.Witness

@[expose] public section

namespace CubicGirthSanity

theorem edgeCount : CubicGirth.independentSetCount (⊤ : SimpleGraph (Fin 2)) = 3 := by
  decide

theorem rejectsCountingAdjacentPair :
    CubicGirth.independentSetCount (⊤ : SimpleGraph (Fin 2)) ≠ 4 := by
  decide

theorem edgelessCount :
    CubicGirth.independentSetCount (⊥ : SimpleGraph (Fin 2)) = 4 := by
  decide

theorem tutteCoxeterCount :
    CubicGirth.independentSetCount CubicGirthWitness.graph = 476187 :=
  CubicGirth.independentSetCount_tutteCoxeter

theorem tutteCoxeterGraphChord : CubicGirth.tutteCoxeterGraph.Adj 0 17 := by
  decide

theorem tutteCoxeterGraphRejectsSecondNeighbour :
    ¬ CubicGirth.tutteCoxeterGraph.Adj 0 2 := by
  decide

theorem girthEightNonvacuous :
    ∃ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj)
      (_ : G.IsRegularOfDegree 3) (_ : 8 ≤ G.egirth), True :=
  ⟨30, by decide, CubicGirthWitness.graph, inferInstance,
    CubicGirthWitness.cubic, CubicGirthWitness.girthEight, trivial⟩

theorem girthSevenNonvacuous :
    ∃ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj)
      (_ : G.IsRegularOfDegree 3) (_ : 7 ≤ G.egirth), True :=
  ⟨30, by decide, CubicGirthWitness.graph, inferInstance,
    CubicGirthWitness.cubic, le_trans (by decide : (7 : ℕ∞) ≤ 8) CubicGirthWitness.girthEight,
    trivial⟩

end CubicGirthSanity
