module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

/-- Every independent vertex subset counts once, including the empty set. -/
def independentSetCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter (fun s : Finset (Fin n) => G.IsIndepSet s)).card

end CubicGirth
