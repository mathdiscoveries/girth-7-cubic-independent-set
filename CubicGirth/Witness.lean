module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace CubicGirthWitness

/-- The 30-cycle with the Tutte–Coxeter LCF chords, in vertex order. -/
def neighbors (v : Fin 30) : List (Fin 30) :=
  match v.val with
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
  | _ => [0, 12, 28]

theorem adjacentSymmetric :
    ∀ x y : Fin 30, y ∈ neighbors x → x ∈ neighbors y := by decide

theorem noLoops : ∀ x : Fin 30, x ∉ neighbors x := by decide

def graph : SimpleGraph (Fin 30) where
  Adj x y := y ∈ neighbors x
  symm := ⟨adjacentSymmetric⟩
  loopless := ⟨noLoops⟩

instance : DecidableRel graph.Adj :=
  fun x y => inferInstanceAs (Decidable (y ∈ neighbors x))

theorem cubic : graph.IsRegularOfDegree 3 := by
  change ∀ v : Fin 30, graph.degree v = 3
  decide

/-- Search trails of a fixed length. Dropping a used edge only discards walks
that could never be cycles. -/
def closesAt (root : Fin 30) :
    ℕ → Fin 30 → List (Sym2 (Fin 30)) → Bool
  | 0, v, _ => v == root
  | k + 1, v, used =>
    (neighbors v).any fun u =>
      decide (s(v,u) ∉ used) && closesAt root k u (s(v,u) :: used)

private theorem detectsTrail {u v : Fin 30} (p : graph.Walk u v)
    (used : List (Sym2 (Fin 30))) (ht : p.edges.Nodup)
    (fresh : ∀ e ∈ p.edges, e ∉ used) :
    closesAt v p.length u used = true := by
  induction p generalizing used with
  | nil => simp [closesAt]
  | @cons x y z h q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at ht
    rw [SimpleGraph.Walk.edges_cons] at fresh
    have hxy := fresh s(x,y) (List.mem_cons_self ..)
    rw [SimpleGraph.Walk.length_cons, closesAt, List.any_eq_true]
    refine ⟨y, h, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hxy, ih _ ht.2 ?_⟩
    intro e he
    simp only [List.mem_cons, not_or]
    exact ⟨fun eq => ht.1 (eq ▸ he), fresh e (List.mem_cons_of_mem _ he)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem shortTrails :
    ∀ x : Fin 30, ∀ k : Fin 5, closesAt x (k.val + 3) x [] = false := by
  decide

theorem girthEight : 8 ≤ graph.egirth := by
  rw [SimpleGraph.le_egirth]
  intro x w hw
  have hmin := hw.three_le_length
  suffices 8 ≤ w.length by exact_mod_cast this
  by_contra! hshort
  let k : Fin 5 := ⟨w.length - 3, by omega⟩
  have hk : k.val + 3 = w.length := by dsimp [k]; omega
  have rejected := shortTrails x k
  rw [hk] at rejected
  have accepted := detectsTrail w [] hw.edges_nodup (by simp)
  simp_all

end CubicGirthWitness
