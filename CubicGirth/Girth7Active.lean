module

public import CubicGirth.Girth7Tree

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Pure-kernel active-leaf polynomial evaluator for girth-7 configurations `(F, E)`

Splits available leaves into those incident to an edge of `E` (`actVerts`) and isolated leaves (`isoMask`).
Isolated leaves do not affect `E`-independence or `leafUncovered`/`leafSideB`, so the sum over
all isolated subsets factors analytically across the 6 `w`-pairs and 3 branches (generalizing
`g8BranchWeight`), reducing 1,891,791 independent leaf subsets across all 5,195
representatives to 475,723 active subsets, using small local polynomial tables and no stored
per-orbit rows.
-/

/-! ### `O(1)` 15-slot polynomial container and `rowEvalReal` -/

/-- Flat 15-slot polynomial container for `D_0..D_14` with `O(1)` pure-kernel access and update. -/
structure PolyVec15 where
  d0  : List ℤ := []
  d1  : List ℤ := []
  d2  : List ℤ := []
  d3  : List ℤ := []
  d4  : List ℤ := []
  d5  : List ℤ := []
  d6  : List ℤ := []
  d7  : List ℤ := []
  d8  : List ℤ := []
  d9  : List ℤ := []
  d10 : List ℤ := []
  d11 : List ℤ := []
  d12 : List ℤ := []
  d13 : List ℤ := []
  d14 : List ℤ := []

def PolyVec15.get (v : PolyVec15) (j : Fin 15) : List ℤ :=
  match j.val with
  | 0  => v.d0  | 1  => v.d1  | 2  => v.d2  | 3  => v.d3  | 4  => v.d4
  | 5  => v.d5  | 6  => v.d6  | 7  => v.d7  | 8  => v.d8  | 9  => v.d9
  | 10 => v.d10 | 11 => v.d11 | 12 => v.d12 | 13 => v.d13 | _  => v.d14

def PolyVec15.addAt (v : PolyVec15) (j : ℕ) (p : List ℤ) : PolyVec15 :=
  match j with
  | 0  => { v with d0  := polyAdd v.d0  p }
  | 1  => { v with d1  := polyAdd v.d1  p }
  | 2  => { v with d2  := polyAdd v.d2  p }
  | 3  => { v with d3  := polyAdd v.d3  p }
  | 4  => { v with d4  := polyAdd v.d4  p }
  | 5  => { v with d5  := polyAdd v.d5  p }
  | 6  => { v with d6  := polyAdd v.d6  p }
  | 7  => { v with d7  := polyAdd v.d7  p }
  | 8  => { v with d8  := polyAdd v.d8  p }
  | 9  => { v with d9  := polyAdd v.d9  p }
  | 10 => { v with d10 := polyAdd v.d10 p }
  | 11 => { v with d11 := polyAdd v.d11 p }
  | 12 => { v with d12 := polyAdd v.d12 p }
  | 13 => { v with d13 := polyAdd v.d13 p }
  | 14 => { v with d14 := polyAdd v.d14 p }
  | _  => v

def PolyVec15.subAt (v : PolyVec15) (j : ℕ) (p : List ℤ) : PolyVec15 :=
  match j with
  | 0  => { v with d0  := polySub v.d0  p }
  | 1  => { v with d1  := polySub v.d1  p }
  | 2  => { v with d2  := polySub v.d2  p }
  | 3  => { v with d3  := polySub v.d3  p }
  | 4  => { v with d4  := polySub v.d4  p }
  | 5  => { v with d5  := polySub v.d5  p }
  | 6  => { v with d6  := polySub v.d6  p }
  | 7  => { v with d7  := polySub v.d7  p }
  | 8  => { v with d8  := polySub v.d8  p }
  | 9  => { v with d9  := polySub v.d9  p }
  | 10 => { v with d10 := polySub v.d10 p }
  | 11 => { v with d11 := polySub v.d11 p }
  | 12 => { v with d12 := polySub v.d12 p }
  | 13 => { v with d13 := polySub v.d13 p }
  | 14 => { v with d14 := polySub v.d14 p }
  | _  => v

/-- A 17-polynomial depth-3 row `(Z, Zv, D_0..D_14)`. -/
structure Row17 where
  pZ  : List ℤ := []
  pZv : List ℤ := []
  pD  : PolyVec15 := {}

def rowEvalReal (r : Row17) (t u : ℝ) (nu : Fin 15 → ℝ) : ℝ :=
  u * polyEvalInt r.pZ t - polyEvalInt r.pZv t -
    ∑ j : Fin 15, nu j * polyEvalInt (r.pD.get j) t

theorem rowEvalReal_default (t u : ℝ) (nu : Fin 15 → ℝ) :
    rowEvalReal {} t u nu = 0 := by
  unfold rowEvalReal
  have hD : ∀ j : Fin 15, polyEvalInt (({} : PolyVec15).get j) t = 0 := by
    intro j; fin_cases j <;> simp [PolyVec15.get, polyEvalInt]
  simp only [hD, mul_zero, Finset.sum_const_zero, sub_zero]
  simp [polyEvalInt]

/-- Componentwise addition of two `Row17` accumulators. In `evalActiveRow` the DFS
combines rows along paths of at most 12 active leaves. -/
def Row17.add : Row17 → Row17 → Row17
  | ⟨aZ, aZv, ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩⟩,
    ⟨bZ, bZv, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩⟩ =>
    ⟨polyAdd aZ bZ, polyAdd aZv bZv,
     ⟨polyAdd a0 b0, polyAdd a1 b1, polyAdd a2 b2, polyAdd a3 b3, polyAdd a4 b4,
      polyAdd a5 b5, polyAdd a6 b6, polyAdd a7 b7, polyAdd a8 b8, polyAdd a9 b9,
      polyAdd a10 b10, polyAdd a11 b11, polyAdd a12 b12, polyAdd a13 b13, polyAdd a14 b14⟩⟩

theorem rowEvalReal_add (a b : Row17) (t u : ℝ) (nu : Fin 15 → ℝ) :
    rowEvalReal (a.add b) t u nu = rowEvalReal a t u nu + rowEvalReal b t u nu := by
  rcases a with ⟨aZ, aZv, ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩⟩
  rcases b with ⟨bZ, bZv, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩⟩
  unfold Row17.add rowEvalReal
  simp only [polyEvalInt_add, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, PolyVec15.get,
    Fin.val_zero, Fin.val_succ]
  ring

/-- Fast polynomial scaling short-circuiting `0` and `1`. -/
def polyScaleFast (c : ℤ) (a : List ℤ) : List ℤ :=
  match c with
  | .ofNat 0 => []
  | .ofNat 1 => a
  | _ => a.map (fun x => c * x)

theorem polyEvalInt_scaleFast (c : ℤ) (a : List ℤ) (t : ℝ) :
    polyEvalInt (polyScaleFast c a) t = (c : ℝ) * polyEvalInt a t := by
  unfold polyScaleFast
  split
  · rw [polyEvalInt_nil]; simp
  · simp
  · exact polyEvalInt_scale _ a t

/-- Fast polynomial multiplication short-circuiting `[]` and `[1]`. -/
def polyMulFast (a b : List ℤ) : List ℤ :=
  match a, b with
  | [], _ => []
  | _, [] => []
  | [.ofNat 1], b => b
  | a, [.ofNat 1] => a
  | a, b =>
    let rec go : List ℤ → List ℤ
      | [] => []
      | [x] => polyScaleFast x b
      | x :: xs => polyAdd (polyScaleFast x b) (0 :: go xs)
    go a

theorem polyEvalInt_mulFast (a b : List ℤ) (t : ℝ) :
    polyEvalInt (polyMulFast a b) t = polyEvalInt a t * polyEvalInt b t := by
  have hgo : ∀ xs : List ℤ, polyEvalInt (polyMulFast.go b xs) t = polyEvalInt xs t * polyEvalInt b t := by
    intro xs
    induction xs with
    | nil => simp [polyMulFast.go, polyEvalInt_nil]
    | cons x rest ih =>
      cases rest with
      | nil =>
        simp only [polyMulFast.go, polyEvalInt_scaleFast, polyEvalInt_cons, polyEvalInt_nil]
        ring
      | cons y ys =>
        simp only [polyMulFast.go, polyEvalInt_add, polyEvalInt_scaleFast, polyEvalInt_cons,
          Int.cast_zero, zero_add] at ih ⊢
        rw [ih]
        ring
  unfold polyMulFast
  split
  · simp [polyEvalInt_nil]
  · simp [polyEvalInt_nil]
  · simp [polyEvalInt_cons, polyEvalInt_nil]
  · simp [polyEvalInt_cons, polyEvalInt_nil]
  · exact hgo _

/-- Strict `Nat` forcing helper so precomputed masks evaluate once before DFS. -/
def forceNat012 (n : ℕ) {α : Type} (k : ℕ → α) : α :=
  match n with | 0 => k 0 | 1 => k 1 | m + 2 => k (m + 2)

theorem forceNat012_eq (n : ℕ) {α : Type} (k : ℕ → α) : forceNat012 n k = k n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Canonical index in `0..14` for ordered pair `(a, b)` with `0 ≤ a < b < 6`. -/
def pairIdxNat (a b : ℕ) : ℕ :=
  match a, b with
  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => 2  | 0, 4 => 3  | 0, 5 => 4
  | 1, 2 => 5  | 1, 3 => 6  | 1, 4 => 7  | 1, 5 => 8
  | 2, 3 => 9  | 2, 4 => 10 | 2, 5 => 11
  | 3, 4 => 12 | 3, 5 => 13
  | 4, 5 => 14
  | _, _ => 15

def PolyVec15.addSideDiff (v : PolyVec15) (sA sB : Fin 6) (p : List ℤ) : PolyVec15 :=
  if sA.val < sB.val then v.addAt (pairIdxNat sA.val sB.val) p
  else if sB.val < sA.val then v.subAt (pairIdxNat sB.val sA.val) p
  else v

theorem polyEvalInt_addAt (v : PolyVec15) (k : Fin 15) (p : List ℤ) (t : ℝ) (j : Fin 15) :
    polyEvalInt ((v.addAt k.val p).get j) t =
      polyEvalInt (v.get j) t + if j = k then polyEvalInt p t else 0 := by
  fin_cases k <;> fin_cases j <;> simp [PolyVec15.addAt, PolyVec15.get, polyEvalInt_add]

theorem polyEvalInt_subAt (v : PolyVec15) (k : Fin 15) (p : List ℤ) (t : ℝ) (j : Fin 15) :
    polyEvalInt ((v.subAt k.val p).get j) t =
      polyEvalInt (v.get j) t - if j = k then polyEvalInt p t else 0 := by
  fin_cases k <;> fin_cases j <;> simp [PolyVec15.subAt, PolyVec15.get, polyEvalInt_sub]

theorem sum_addSideDiff (v : PolyVec15) (sA sB : Fin 6) (p : List ℤ) (t : ℝ) (nu : Fin 15 → ℝ) :
    (∑ j : Fin 15, nu j * polyEvalInt ((v.addSideDiff sA sB p).get j) t) =
    (∑ j : Fin 15, nu j * polyEvalInt (v.get j) t) +
      (∑ j : Fin 15, nu j *
        ((if sA = d3PairA j ∧ sB = d3PairB j then (1 : ℝ) else 0) -
         (if sA = d3PairB j ∧ sB = d3PairA j then (1 : ℝ) else 0))) * polyEvalInt p t := by
  have hlt : ∀ a b : Fin 6, a.val < b.val → pairIdxNat a.val b.val < 15 := by decide
  have hiff : ∀ (a b : Fin 6) (j : Fin 15), a.val < b.val →
      ((a = d3PairA j ∧ b = d3PairB j) ↔ j.val = pairIdxNat a.val b.val) := by decide
  have hrev : ∀ (a b : Fin 6) (j : Fin 15), a.val < b.val →
      ¬(a = d3PairB j ∧ b = d3PairA j) := by decide
  have hdiag : ∀ (a : Fin 6) (j : Fin 15), ¬(a = d3PairA j ∧ a = d3PairB j) := by decide
  have hpt : ∀ j : Fin 15,
      polyEvalInt ((v.addSideDiff sA sB p).get j) t =
        polyEvalInt (v.get j) t +
          ((if sA = d3PairA j ∧ sB = d3PairB j then (1 : ℝ) else 0) -
           (if sA = d3PairB j ∧ sB = d3PairA j then (1 : ℝ) else 0)) * polyEvalInt p t := by
    intro j
    unfold PolyVec15.addSideDiff
    by_cases h1 : sA.val < sB.val
    · simp only [h1, ↓reduceIte]
      let k : Fin 15 := ⟨pairIdxNat sA.val sB.val, hlt sA sB h1⟩
      have hk : pairIdxNat sA.val sB.val = k.val := rfl
      rw [hk, polyEvalInt_addAt]
      have hno := hrev sA sB j h1
      have hjk : (sA = d3PairA j ∧ sB = d3PairB j) ↔ j = k := by
        rw [hiff sA sB j h1, Fin.ext_iff]
      simp only [hno, ↓reduceIte]
      by_cases hj : j = k
      · simp only [hjk.mpr hj, hj, and_self, ↓reduceIte]; ring
      · simp only [hj, show ¬(sA = d3PairA j ∧ sB = d3PairB j) from fun hc => hj (hjk.mp hc), ↓reduceIte]; ring
    · simp only [h1, ↓reduceIte]
      by_cases h2 : sB.val < sA.val
      · simp only [h2, ↓reduceIte]
        let k : Fin 15 := ⟨pairIdxNat sB.val sA.val, hlt sB sA h2⟩
        have hk : pairIdxNat sB.val sA.val = k.val := rfl
        rw [hk, polyEvalInt_subAt]
        have hno : ¬(sA = d3PairA j ∧ sB = d3PairB j) := fun hc =>
          hrev sB sA j h2 ⟨hc.2, hc.1⟩
        have hjk : (sA = d3PairB j ∧ sB = d3PairA j) ↔ j = k := by
          rw [and_comm, hiff sB sA j h2, Fin.ext_iff]
        simp only [hno, ↓reduceIte]
        by_cases hj : j = k
        · simp only [hjk.mpr hj, hj, and_self, ↓reduceIte]; ring
        · simp only [hj, show ¬(sA = d3PairB j ∧ sB = d3PairA j) from fun hc => hj (hjk.mp hc), ↓reduceIte]; ring
      · simp only [h2, ↓reduceIte]
        have heq : sA = sB := Fin.ext (by omega)
        subst heq
        simp only [hdiag sA j, show ¬(sA = d3PairB j ∧ sA = d3PairA j) from fun h => hdiag sA j ⟨h.2, h.1⟩, ↓reduceIte]
        ring
  simp_rw [hpt]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-! ### Fast precomputed interior polynomials & shift helper -/

/-- Multiply a polynomial by `t^c` by prepending `c` zeros (returns `[]` if `p = []`). -/
def polyShift : ℕ → List ℤ → List ℤ
  | _, [] => []
  | 0, p => p
  | c + 1, p => 0 :: polyShift c p

theorem polyEvalInt_shift (c : ℕ) (p : List ℤ) (t : ℝ) :
    polyEvalInt (polyShift c p) t = t ^ c * polyEvalInt p t := by
  cases p with
  | nil => simp [polyShift, polyEvalInt]
  | cons a tl =>
    induction c with
    | zero => simp [polyShift]
    | succ c ih =>
      unfold polyShift
      have hcons : ∀ (q : List ℤ), polyEvalInt (0 :: q) t = t * polyEvalInt q t := by
        intro q
        unfold polyEvalInt
        simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
          Int.cast_zero, pow_zero, mul_one, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hget : (0 :: q).getD (k + 1) 0 = q.getD k 0 := rfl
        rw [hget, pow_succ']
        ring
      rw [hcons, ih, pow_succ']
      ring

/-- Precomputed `d3InteriorI` by sorted sum / values `(m0, m1, m2)` (`m0, m1, m2 ∈ {0, 1, 2}`). -/
def d3IntIFast (m0 m1 m2 : ℕ) : List ℤ :=
  match m0, m1, m2 with
  | 0, 0, 0 => [1, 4, 3, 1]
  | 0, 0, 1 | 0, 1, 0 | 1, 0, 0 => [1, 5, 6, 2]
  | 0, 0, 2 | 0, 2, 0 | 2, 0, 0 => [1, 6, 10, 6, 1]
  | 0, 1, 1 | 1, 0, 1 | 1, 1, 0 => [1, 6, 10, 5]
  | 0, 1, 2 | 0, 2, 1 | 1, 0, 2 | 1, 2, 0 | 2, 0, 1 | 2, 1, 0 => [1, 7, 15, 12, 3]
  | 0, 2, 2 | 2, 0, 2 | 2, 2, 0 => [1, 8, 21, 23, 11, 2]
  | 1, 1, 1 => [1, 7, 15, 11, 1]
  | 1, 1, 2 | 1, 2, 1 | 2, 1, 1 => [1, 8, 21, 22, 8, 1]
  | 1, 2, 2 | 2, 1, 2 | 2, 2, 1 => [1, 9, 28, 38, 23, 7, 1]
  | 2, 2, 2 => [1, 10, 36, 60, 50, 24, 7, 1]
  | _, _, _ => d3InteriorI m0 m1 m2

/-- Precomputed `d3InteriorIv m0 m1 m2 = t * (1 + t)^(m0 + m1 + m2)` for free counts in `{0,1,2}`. -/
def d3IntIvFast (m0 m1 m2 : ℕ) : List ℤ :=
  match m0 + m1 + m2 with
  | 0 => [0, 1]
  | 1 => [0, 1, 1]
  | 2 => [0, 1, 2, 1]
  | 3 => [0, 1, 3, 3, 1]
  | 4 => [0, 1, 4, 6, 4, 1]
  | 5 => [0, 1, 5, 10, 10, 5, 1]
  | 6 => [0, 1, 6, 15, 20, 15, 6, 1]
  | _ => d3InteriorIv m0 m1 m2

theorem d3IntIFast_eq (m0 m1 m2 : Fin 3) (t : ℝ) :
    polyEvalInt (d3IntIFast m0.val m1.val m2.val) t =
      polyEvalInt (d3InteriorI m0.val m1.val m2.val) t := by
  have heq : ∀ a b c : Fin 3,
      ∀ k ∈ Finset.range 10, polyAt (d3IntIFast a.val b.val c.val) k =
        polyAt (d3InteriorI a.val b.val c.val) k := by decide
  have hlen1 : (d3IntIFast m0.val m1.val m2.val).length ≤ 10 := by
    fin_cases m0 <;> fin_cases m1 <;> fin_cases m2 <;> decide
  have hlen2 : (d3InteriorI m0.val m1.val m2.val).length ≤ 10 := by
    fin_cases m0 <;> fin_cases m1 <;> fin_cases m2 <;> decide
  rw [polyEvalInt_eq_sum _ 9 hlen1, polyEvalInt_eq_sum _ 9 hlen2]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [heq m0 m1 m2 k hk]

theorem d3IntIvFast_eq (m0 m1 m2 : Fin 3) (t : ℝ) :
    polyEvalInt (d3IntIvFast m0.val m1.val m2.val) t =
      polyEvalInt (d3InteriorIv m0.val m1.val m2.val) t := by
  have heq : ∀ a b c : Fin 3,
      ∀ k ∈ Finset.range 9, polyAt (d3IntIvFast a.val b.val c.val) k =
        polyAt (d3InteriorIv a.val b.val c.val) k := by decide
  have hlen1 : (d3IntIvFast m0.val m1.val m2.val).length ≤ 9 := by
    fin_cases m0 <;> fin_cases m1 <;> fin_cases m2 <;> decide
  have hlen2 : (d3InteriorIv m0.val m1.val m2.val).length ≤ 9 := by
    fin_cases m0 <;> fin_cases m1 <;> fin_cases m2 <;> decide
  rw [polyEvalInt_eq_sum _ 8 hlen1, polyEvalInt_eq_sum _ 8 hlen2]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [heq m0 m1 m2 k hk]

/-! ### Exact isolated-leaf `w`-pair and branch weight polynomials -/

/-- `w`-pair polynomial for `freeW (La || Li) = true`: `1` if `La` leaves `w` free, else `0`. -/
def wStayPoly (freeA : Bool) : List ℤ :=
  if freeA then [1] else []

/-- `w`-pair polynomial for `freeW (La || Li) = false` with `isoCnt ∈ {0, 1, 2}` isolated leaves. -/
def wKillPoly (freeA : Bool) (isoCnt : ℕ) : List ℤ :=
  if freeA then
    match isoCnt with
    | 0 => []
    | 1 => [0, 1]
    | _ => [0, 2, 1]
  else
    match isoCnt with
    | 0 => [1]
    | 1 => [1, 1]
    | _ => [1, 2, 1]

/-- Branch weight polynomial for `m ∈ {0, 1, 2}` free `w`-vertices in branch `i`. -/
def actBranchWeight (free0 : Bool) (iso0 : ℕ) (free1 : Bool) (iso1 : ℕ) (m : ℕ) : List ℤ :=
  let s0 := wStayPoly free0
  let k0 := wKillPoly free0 iso0
  let s1 := wStayPoly free1
  let k1 := wKillPoly free1 iso1
  match m with
  | 2 => polyMul s0 s1
  | 1 => polyAdd (polyMul s0 k1) (polyMul k0 s1)
  | _ => polyMul k0 k1

/-- Direct lookup table for `actBranchWeight` (zero polynomial multiplications in pure kernel). -/
def actBWFast (free0 : Bool) (iso0 : ℕ) (free1 : Bool) (iso1 : ℕ) (m : ℕ) : List ℤ :=
  match free0, iso0, free1, iso1, m with
  | true, _, true, _, 2 => [1]
  | _, _, _, _, 2 => []
  | true, 0, true, 0, 1 => []
  | true, 0, true, 1, 1 => [0, 1]
  | true, 0, true, _, 1 => [0, 2, 1]
  | true, 1, true, 0, 1 => [0, 1]
  | true, 1, true, 1, 1 => [0, 2]
  | true, 1, true, _, 1 => [0, 3, 1]
  | true, _, true, 0, 1 => [0, 2, 1]
  | true, _, true, 1, 1 => [0, 3, 1]
  | true, _, true, _, 1 => [0, 4, 2]
  | true, _, false, 0, 1 => [1]
  | true, _, false, 1, 1 => [1, 1]
  | true, _, false, _, 1 => [1, 2, 1]
  | false, 0, true, _, 1 => [1]
  | false, 1, true, _, 1 => [1, 1]
  | false, _, true, _, 1 => [1, 2, 1]
  | false, _, false, _, 1 => []
  | true, 0, true, _, _ => []
  | true, _, true, 0, _ => []
  | true, 1, true, 1, _ => [0, 0, 1]
  | true, 1, true, _, _ => [0, 0, 2, 1]
  | true, _, true, 1, _ => [0, 0, 2, 1]
  | true, _, true, _, _ => [0, 0, 4, 4, 1]
  | true, 0, false, _, _ => []
  | true, 1, false, 0, _ => [0, 1]
  | true, 1, false, 1, _ => [0, 1, 1]
  | true, 1, false, _, _ => [0, 1, 2, 1]
  | true, _, false, 0, _ => [0, 2, 1]
  | true, _, false, 1, _ => [0, 2, 3, 1]
  | true, _, false, _, _ => [0, 2, 5, 4, 1]
  | false, _, true, 0, _ => []
  | false, 0, true, 1, _ => [0, 1]
  | false, 1, true, 1, _ => [0, 1, 1]
  | false, _, true, 1, _ => [0, 1, 2, 1]
  | false, 0, true, _, _ => [0, 2, 1]
  | false, 1, true, _, _ => [0, 2, 3, 1]
  | false, _, true, _, _ => [0, 2, 5, 4, 1]
  | false, 0, false, 0, _ => [1]
  | false, 0, false, 1, _ => [1, 1]
  | false, 0, false, _, _ => [1, 2, 1]
  | false, 1, false, 0, _ => [1, 1]
  | false, 1, false, 1, _ => [1, 2, 1]
  | false, 1, false, _, _ => [1, 3, 3, 1]
  | false, _, false, 0, _ => [1, 2, 1]
  | false, _, false, 1, _ => [1, 3, 3, 1]
  | false, _, false, _, _ => [1, 4, 6, 4, 1]

theorem actBWFast_eq (f0 f1 : Bool) (i0 i1 m : Fin 3) :
    actBWFast f0 i0.val f1 i1.val m.val = actBranchWeight f0 i0.val f1 i1.val m.val := by
  have h : ∀ (a b : Bool) (x y k : Fin 3),
      actBWFast a x.val b y.val k.val = actBranchWeight a x.val b y.val k.val := by decide
  exact h f0 f1 i0 i1 m

/-! ### Fast active-leaf bitmask DFS evaluator -/

/-- 12-bit adjacency mask of leaf `l` in `Emask`. -/
def leafAdjMask (Emask l : ℕ) : ℕ :=
  let rec go (l' acc : ℕ) : ℕ :=
    match l' with
    | 0 => acc
    | k + 1 => go k (if eBitSet Emask l k then acc ||| (1 <<< k) else acc)
  go 12 0

/-- Bitmask of leaves covered by `Lmask` under `adj`. -/
def coveredMask (adj : List ℕ) (Lmask : ℕ) : ℕ :=
  let rec go (l : ℕ) : List ℕ → ℕ → ℕ
    | [], acc => acc
    | a :: rest, acc =>
      go (l + 1) rest (if ((Lmask >>> l) &&& 1) == 1 then acc ||| a else acc)
  go 0 adj 0

/-- Compute `sideB` on branch `br ∈ {0, 1, 2}` from uncovered bitmask `U`. -/
def sideBOfUncov (U br : ℕ) : Fin 6 :=
  let u0 := ((U >>> (4 * br)) &&& 1) + ((U >>> (4 * br + 1)) &&& 1)
  let u1 := ((U >>> (4 * br + 2)) &&& 1) + ((U >>> (4 * br + 3)) &&& 1)
  pairCode u0 u1

def popCount12 (mask : ℕ) : ℕ :=
  let rec go (l acc : ℕ) : ℕ :=
    match l with
    | 0 => acc
    | k + 1 => go k (acc + ((mask >>> k) &&& 1))
  go 12 0

/-- Compute the isolated-leaf factored contribution of one active independent leaf mask `Lmask`,
given its pre-accumulated covered mask `cov`, popcount `c`, and hoisted per-`w`-pair isolated counts. -/
def addActiveContribution (Fmask i00 i01 i10 i11 i20 i21 Lmask cov c : ℕ) : Row17 :=
  let U := Fmask &&& (4095 - (cov &&& 4095))
  let sB0 := sideBOfUncov U 0
  let sB1 := sideBOfUncov U 1
  let sB2 := sideBOfUncov U 2
  let f00 := ((Lmask >>> 0) &&& 3) == 0
  let f01 := ((Lmask >>> 2) &&& 3) == 0
  let f10 := ((Lmask >>> 4) &&& 3) == 0
  let f11 := ((Lmask >>> 6) &&& 3) == 0
  let f20 := ((Lmask >>> 8) &&& 3) == 0
  let f21 := ((Lmask >>> 10) &&& 3) == 0
  ([0, 1, 2]).foldl (fun a0 m0 =>
    let w0 := actBWFast f00 i00 f01 i01 m0
    if w0.isEmpty then a0 else
    ([0, 1, 2]).foldl (fun a1 m1 =>
      let w1 := actBWFast f10 i10 f11 i11 m1
      if w1.isEmpty then a1 else
      let w01 := polyMulFast w0 w1
      ([0, 1, 2]).foldl (fun a2 m2 =>
        let w2 := actBWFast f20 i20 f21 i21 m2
        if w2.isEmpty then a2 else
        let w := polyMulFast w01 w2
        let termZ := polyShift c (polyMulFast w (d3IntIFast m0 m1 m2))
        let termZv := polyShift c (polyMulFast w (d3IntIvFast m0 m1 m2))
        let d1 := a2.pD.addSideDiff (pairCode m1 m2) sB0 termZ
        let d2 := d1.addSideDiff (pairCode m0 m2) sB1 termZ
        let d3 := d2.addSideDiff (pairCode m0 m1) sB2 termZ
        { pZ := polyAdd a2.pZ termZ, pZv := polyAdd a2.pZv termZv, pD := d3 }) a1) a0) {}

/-- Balanced-tree DFS over active vertices `(v, adj_v)` (depth `≤ 12`, zero `maxRecDepth` blowup). -/
def activeDfs (Fmask i00 i01 i10 i11 i20 i21 : ℕ) :
    List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Row17
  | [], Lmask, cov, c, _ => addActiveContribution Fmask i00 i01 i10 i11 i20 i21 Lmask cov c
  | (v, av) :: rest, Lmask, cov, c, forb =>
    let r0 := activeDfs Fmask i00 i01 i10 i11 i20 i21 rest Lmask cov c forb
    if ((forb >>> v) &&& 1) == 0 then
      r0.add (activeDfs Fmask i00 i01 i10 i11 i20 i21 rest
        (Lmask ||| (1 <<< v)) (cov ||| av) (c + 1) (forb ||| av))
    else r0

/-- Pure-kernel active-leaf evaluator for any `(Fmask, Emask)` (`Fmask < 4096`). -/
def evalActiveRow (Fmask Emask : ℕ) : Row17 :=
  let actVerts : List (ℕ × ℕ) :=
    (List.range 12).filterMap fun l =>
      let av := leafAdjMask Emask l
      if (((Fmask >>> l) &&& 1) == 1) && (av != 0) then some (l, av) else none
  let isoMask : ℕ :=
    (List.range 12).foldl (fun acc l =>
      if (((Fmask >>> l) &&& 1) == 1) && (leafAdjMask Emask l == 0) then
        acc ||| (1 <<< l)
      else acc) 0
  forceNat012 (((isoMask >>> 0) &&& 1) + ((isoMask >>> 1) &&& 1)) fun i00 =>
  forceNat012 (((isoMask >>> 2) &&& 1) + ((isoMask >>> 3) &&& 1)) fun i01 =>
  forceNat012 (((isoMask >>> 4) &&& 1) + ((isoMask >>> 5) &&& 1)) fun i10 =>
  forceNat012 (((isoMask >>> 6) &&& 1) + ((isoMask >>> 7) &&& 1)) fun i11 =>
  forceNat012 (((isoMask >>> 8) &&& 1) + ((isoMask >>> 9) &&& 1)) fun i20 =>
  forceNat012 (((isoMask >>> 10) &&& 1) + ((isoMask >>> 11) &&& 1)) fun i21 =>
    activeDfs Fmask i00 i01 i10 i11 i20 i21 actVerts 0 0 0 0

/-! ### Exact soundness theorem: `rowEvalReal (evalActiveRow Fmask Emask) = configSlackReal` -/

theorem EOfMask_symm (Emask : ℕ) (l1 l2 : Fin 12) :
    EOfMask Emask l1 l2 = EOfMask Emask l2 l1 := by
  rw [← eBitSet_eq_EOfMask, ← eBitSet_eq_EOfMask]
  unfold eBitSet
  rw [crossPairIdx_comm]

theorem EOfMask_irrefl (Emask : ℕ) (l : Fin 12) :
    EOfMask Emask l l = false := by
  rw [← eBitSet_eq_EOfMask]
  unfold eBitSet crossPairIdx
  simp

private theorem nat_testBit_eq_mod_two (x k : ℕ) :
    x.testBit k = decide ((x >>> k) % 2 = 1) := by
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  rcases (by omega : (x >>> k) % 2 = 0 ∨ (x >>> k) % 2 = 1) with h | h <;> simp [h]

private theorem and_one_eq_ite_testBit (x k : ℕ) :
    ((x >>> k) &&& 1) = if x.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, nat_testBit_eq_mod_two]
  rcases (by omega : (x >>> k) % 2 = 0 ∨ (x >>> k) % 2 = 1) with h | h <;> simp [h]

private theorem and_one_beq_one (x k : ℕ) :
    (((x >>> k) &&& 1) == 1) = x.testBit k := by
  rw [and_one_eq_ite_testBit]; cases x.testBit k <;> rfl

private theorem and_one_beq_zero (x k : ℕ) :
    (((x >>> k) &&& 1) == 0) = !(x.testBit k) := by
  rw [and_one_eq_ite_testBit]; cases x.testBit k <;> rfl

private theorem testBit_one_shiftLeft_eq (a k : ℕ) :
    (1 <<< a).testBit k = decide (a = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = k
  · subst h; simp
  · simp only [h, decide_false]
    apply Bool.eq_false_iff.mpr
    intro htrue
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
    have hk0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp htrue.2
    omega

private theorem leafAdjMask_go_testBit (Emask l n acc k : ℕ) :
    (leafAdjMask.go Emask l n acc).testBit k =
      (acc.testBit k || (List.range n).any fun l' => eBitSet Emask l l' && decide (l' = k)) := by
  induction n generalizing acc with
  | zero => simp [leafAdjMask.go]
  | succ m ih =>
    unfold leafAdjMask.go
    rw [ih, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases he : eBitSet Emask l m
    · simp
    · simp only [Bool.true_and, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft_eq, Bool.or_assoc]
      rw [Bool.or_comm (decide (m = k))]

theorem leafAdjMask_testBit (Emask : ℕ) (l k : Fin 12) :
    (leafAdjMask Emask l.val).testBit k.val = EOfMask Emask l k := by
  unfold leafAdjMask
  rw [leafAdjMask_go_testBit, Nat.zero_testBit, Bool.false_or, ← eBitSet_eq_EOfMask]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨m, _, he, rfl⟩; exact he
  · intro he; exact ⟨k.val, k.isLt, he, rfl⟩

theorem leafAdjMask_lt (Emask l : ℕ) : leafAdjMask Emask l < 4096 := by
  have hgo : ∀ n acc, n ≤ 12 → acc < 4096 → leafAdjMask.go Emask l n acc < 4096 := by
    intro n
    induction n with
    | zero => intro acc _ h; exact h
    | succ m ih =>
      intro acc hm hacc
      unfold leafAdjMask.go
      apply ih _ (by omega)
      cases eBitSet Emask l m
      · exact hacc
      · simp only [↓reduceIte]
        have h1 : 1 <<< m < 4096 := by
          rw [Nat.shiftLeft_eq, one_mul]
          calc 2 ^ m < 2 ^ 12 := Nat.pow_lt_pow_right (by decide) (by omega)
            _ = 4096 := by decide
        exact Nat.or_lt_two_pow (n := 12) hacc h1
  exact hgo 12 0 le_rfl (by decide)

theorem leafAdjMask_eq_zero_iff (Emask : ℕ) (l : Fin 12) :
    leafAdjMask Emask l.val = 0 ↔ ∀ k : Fin 12, EOfMask Emask l k = false := by
  constructor
  · intro h0 k
    rw [← leafAdjMask_testBit, h0, Nat.zero_testBit]
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < 12
    · exact (leafAdjMask_testBit Emask l ⟨k, hk⟩).trans (hall ⟨k, hk⟩)
    · have hlt := leafAdjMask_lt Emask l.val
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (by
        calc 4096 = 2 ^ 12 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)))

private theorem popCount12_eq_leafCard (Lmask : ℕ) :
    popCount12 Lmask = leafCard (FOfMask Lmask) := by
  have hgo : ∀ n acc, popCount12.go Lmask n acc =
      acc + ((Finset.range n).filter (fun k => Lmask.testBit k = true)).card := by
    intro n
    induction n with
    | zero => intro acc; simp [popCount12.go]
    | succ m ih =>
      intro acc
      unfold popCount12.go
      rw [ih, Finset.range_add_one, Finset.filter_insert, and_one_eq_ite_testBit]
      split_ifs with hb
      · rw [Finset.card_insert_of_notMem (by simp)]; omega
      · omega
  unfold popCount12 leafCard
  rw [hgo 12 0, zero_add]
  refine Finset.card_bij (fun k hk => ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, by rw [FOfMask_eq_testBit]; exact hk.2⟩
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro l hl
    rw [Finset.mem_filter, FOfMask_eq_testBit] at hl
    exact ⟨l.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l.isLt, hl.2⟩, rfl⟩

private theorem coveredMask_testBit (Emask Lmask : ℕ) (k : Fin 12) :
    (coveredMask ((List.range 12).map (leafAdjMask Emask)) Lmask).testBit k.val =
      decide (∃ l : Fin 12, (EOfMask Emask k l && FOfMask Lmask l) = true) := by
  have hgo : ∀ (start : ℕ) (ls : List ℕ) (acc : ℕ),
      (coveredMask.go Lmask start ls acc).testBit k.val =
        (acc.testBit k.val || (List.range ls.length).any fun i =>
          Lmask.testBit (start + i) && (ls.getD i 0).testBit k.val) := by
    intro start ls
    induction ls generalizing start with
    | nil => intro acc; simp [coveredMask.go]
    | cons hd tl ih =>
      intro acc
      unfold coveredMask.go
      rw [ih (start + 1), List.length_cons]
      have hrange : ∀ f : ℕ → Bool,
          (List.range (tl.length + 1)).any f = (f 0 || (List.range tl.length).any (fun i => f (i + 1))) := by
        intro f
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true]
        constructor
        · rintro ⟨x, hx, hfx⟩
          cases x with
          | zero => exact Or.inl hfx
          | succ y => exact Or.inr ⟨y, by omega, hfx⟩
        · rintro (h0 | ⟨y, hy, hfy⟩)
          · exact ⟨0, by omega, h0⟩
          · exact ⟨y + 1, by omega, hfy⟩
      rw [hrange, and_one_beq_one]
      have htail :
          (List.range tl.length).any (fun i => Lmask.testBit (start + (i + 1)) && ((hd :: tl).getD (i + 1) 0).testBit k.val) =
          (List.range tl.length).any (fun i => Lmask.testBit (start + 1 + i) && (tl.getD i 0).testBit k.val) := by
        congr 1; funext i
        have : start + (i + 1) = start + 1 + i := by omega
        rw [this]; rfl
      rw [htail]
      cases hL : Lmask.testBit start
      · simp
      · simp [Nat.testBit_or, Bool.or_assoc]
  unfold coveredMask
  rw [hgo 0 _ 0, Nat.zero_testBit, Bool.false_or, List.length_map, List.length_range]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add]
  constructor
  · rintro ⟨i, hi, hL, hA⟩
    refine ⟨⟨i, hi⟩, ?_, by rw [FOfMask_eq_testBit]; exact hL⟩
    have hget : ((List.range 12).map (leafAdjMask Emask)).getD i 0 = leafAdjMask Emask i := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hget] at hA
    rw [EOfMask_symm, ← leafAdjMask_testBit Emask ⟨i, hi⟩ k]
    exact hA
  · rintro ⟨l, hE, hL⟩
    refine ⟨l.val, l.isLt, by rw [← FOfMask_eq_testBit]; exact hL, ?_⟩
    have hget : ((List.range 12).map (leafAdjMask Emask)).getD l.val 0 = leafAdjMask Emask l.val := by
      simp [List.getD_eq_getElem?_getD, l.isLt]
    rw [hget, leafAdjMask_testBit Emask l k, EOfMask_symm]
    exact hE

private theorem uncovMask_testBit (Fmask Emask Lmask : ℕ) (k : Fin 12) :
    (Fmask &&& (4095 - (coveredMask ((List.range 12).map (leafAdjMask Emask)) Lmask &&& 4095))).testBit k.val =
      leafUncovered (FOfMask Fmask) (EOfMask Emask) (FOfMask Lmask) k := by
  have hsub_pow : ∀ (n y : ℕ), y < 2 ^ n → y + (y ^^^ (2 ^ n - 1)) = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have hy0 : y = 0 := by omega
      rw [hy0]; decide
    | succ n ih =>
      intro y hy
      have hpow : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
      have hy2 : y / 2 < 2 ^ n := by omega
      have hrec := ih (y / 2) hy2
      have hxor : y ^^^ (2 ^ (n + 1) - 1) = 2 * ((y / 2) ^^^ (2 ^ n - 1)) + (1 - y % 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor]
        cases i with
        | zero =>
          rw [nat_testBit_eq_mod_two, nat_testBit_eq_mod_two, nat_testBit_eq_mod_two,
              Nat.shiftRight_zero, Nat.shiftRight_zero, Nat.shiftRight_zero, hpow]
          have h1 : (2 * (2 ^ n - 1) + 1) % 2 = 1 := by omega
          rw [h1]
          rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hm | hm
          · simp [hm]
          · simp [hm]
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hpow]
          have hdiv1 : (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 := by omega
          have hdiv2 : (2 * (y / 2 ^^^ (2 ^ n - 1)) + (1 - y % 2)) / 2 = y / 2 ^^^ (2 ^ n - 1) := by omega
          rw [hdiv1, hdiv2, Nat.testBit_xor]
      omega
  have hsub4095 : ∀ (x : ℕ) (m : ℕ), m < 12 → (4095 - (x &&& 4095)).testBit m = !x.testBit m := by
    intro x m hm
    have hlt : x &&& 4095 < 2 ^ 12 := by
      have : x &&& 4095 ≤ 4095 := Nat.and_le_right
      omega
    have hx : (x &&& 4095).testBit m = x.testBit m := by
      rw [Nat.testBit_and]
      have hb : (4095 : ℕ).testBit m = true := by
        have : ∀ r : Fin 12, (4095 : ℕ).testBit r.val = true := by decide
        exact this ⟨m, hm⟩
      rw [hb, Bool.and_true]
    rw [← hx]
    have hsub_xor : 4095 - (x &&& 4095) = (x &&& 4095) ^^^ 4095 := by
      have h1 := hsub_pow 12 (x &&& 4095) hlt
      change (x &&& 4095) + ((x &&& 4095) ^^^ 4095) = 4095 at h1
      omega
    rw [hsub_xor, Nat.testBit_xor]
    have hb : (4095 : ℕ).testBit m = true := by
      have : ∀ r : Fin 12, (4095 : ℕ).testBit r.val = true := by decide
      exact this ⟨m, hm⟩
    rw [hb, Bool.xor_true]
  rw [Nat.testBit_and, hsub4095 _ k.val k.isLt, coveredMask_testBit, ← FOfMask_eq_testBit]
  unfold leafUncovered
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_exists]
  simp only [Bool.eq_false_iff]

private theorem sideBOfUncov_eq (Fmask Emask Lmask : ℕ) (i : Fin 3) :
    sideBOfUncov (Fmask &&& (4095 - (coveredMask ((List.range 12).map (leafAdjMask Emask)) Lmask &&& 4095))) i.val =
      leafSideB (FOfMask Fmask) (EOfMask Emask) (FOfMask Lmask) i := by
  unfold sideBOfUncov leafSideB leafUncovW
  let U := Fmask &&& (4095 - (coveredMask ((List.range 12).map (leafAdjMask Emask)) Lmask &&& 4095))
  have h00 := uncovMask_testBit Fmask Emask Lmask (leafIdx i 0 0)
  have h01 := uncovMask_testBit Fmask Emask Lmask (leafIdx i 0 1)
  have h10 := uncovMask_testBit Fmask Emask Lmask (leafIdx i 1 0)
  have h11 := uncovMask_testBit Fmask Emask Lmask (leafIdx i 1 1)
  change pairCode (((U >>> (leafIdx i 0 0).val) &&& 1) + ((U >>> (leafIdx i 0 1).val) &&& 1))
                  (((U >>> (leafIdx i 1 0).val) &&& 1) + ((U >>> (leafIdx i 1 1).val) &&& 1)) = _
  rw [and_one_eq_ite_testBit U (leafIdx i 0 0).val, and_one_eq_ite_testBit U (leafIdx i 0 1).val,
      and_one_eq_ite_testBit U (leafIdx i 1 0).val, and_one_eq_ite_testBit U (leafIdx i 1 1).val,
      h00, h01, h10, h11]

private theorem rowEvalReal_fold27
    (f00 f01 f10 f11 f20 f21 : Bool) (i00 i01 i10 i11 i20 i21 c : ℕ)
    (hi00 : i00 < 3) (hi01 : i01 < 3) (hi10 : i10 < 3) (hi11 : i11 < 3) (hi20 : i20 < 3) (hi21 : i21 < 3)
    (sB0 sB1 sB2 : Fin 6) (t u : ℝ) (nu : Fin 15 → ℝ) :
    rowEvalReal (([0, 1, 2]).foldl (fun a0 m0 =>
      let w0 := actBWFast f00 i00 f01 i01 m0
      if w0.isEmpty then a0 else
      ([0, 1, 2]).foldl (fun a1 m1 =>
        let w1 := actBWFast f10 i10 f11 i11 m1
        if w1.isEmpty then a1 else
        let w01 := polyMulFast w0 w1
        ([0, 1, 2]).foldl (fun a2 m2 =>
          let w2 := actBWFast f20 i20 f21 i21 m2
          if w2.isEmpty then a2 else
          let w := polyMulFast w01 w2
          let termZ := polyShift c (polyMulFast w (d3IntIFast m0 m1 m2))
          let termZv := polyShift c (polyMulFast w (d3IntIvFast m0 m1 m2))
          let d1 := a2.pD.addSideDiff (pairCode m1 m2) sB0 termZ
          let d2 := d1.addSideDiff (pairCode m0 m2) sB1 termZ
          let d3 := d2.addSideDiff (pairCode m0 m1) sB2 termZ
          { pZ := polyAdd a2.pZ termZ, pZv := polyAdd a2.pZv termZv, pD := d3 }) a1) a0) {}) t u nu =
      t ^ c *
        ∑ m0 : Fin 3, ∑ m1 : Fin 3, ∑ m2 : Fin 3,
          (polyEvalInt (actBranchWeight f00 i00 f01 i01 m0.val) t *
           polyEvalInt (actBranchWeight f10 i10 f11 i11 m1.val) t *
           polyEvalInt (actBranchWeight f20 i20 f21 i21 m2.val) t) *
          (u * polyEvalInt (d3InteriorI m0.val m1.val m2.val) t -
           polyEvalInt (d3InteriorIv m0.val m1.val m2.val) t -
           (∑ j : Fin 15, nu j *
             (((if pairCode m1.val m2.val = d3PairA j ∧ sB0 = d3PairB j then (1 : ℝ) else 0) -
               (if pairCode m1.val m2.val = d3PairB j ∧ sB0 = d3PairA j then (1 : ℝ) else 0)) +
              ((if pairCode m0.val m2.val = d3PairA j ∧ sB1 = d3PairB j then (1 : ℝ) else 0) -
               (if pairCode m0.val m2.val = d3PairB j ∧ sB1 = d3PairA j then (1 : ℝ) else 0)) +
              ((if pairCode m0.val m1.val = d3PairA j ∧ sB2 = d3PairB j then (1 : ℝ) else 0) -
               (if pairCode m0.val m1.val = d3PairB j ∧ sB2 = d3PairA j then (1 : ℝ) else 0)))) *
           polyEvalInt (d3InteriorI m0.val m1.val m2.val) t) := by
  have heq0 : ∀ m : Fin 3, actBWFast f00 i00 f01 i01 m.val = actBranchWeight f00 i00 f01 i01 m.val :=
    fun m => actBWFast_eq f00 f01 ⟨i00, hi00⟩ ⟨i01, hi01⟩ m
  have heq1 : ∀ m : Fin 3, actBWFast f10 i10 f11 i11 m.val = actBranchWeight f10 i10 f11 i11 m.val :=
    fun m => actBWFast_eq f10 f11 ⟨i10, hi10⟩ ⟨i11, hi11⟩ m
  have heq2 : ∀ m : Fin 3, actBWFast f20 i20 f21 i21 m.val = actBranchWeight f20 i20 f21 i21 m.val :=
    fun m => actBWFast_eq f20 f21 ⟨i20, hi20⟩ ⟨i21, hi21⟩ m
  let term (m0 m1 m2 : Fin 3) : ℝ :=
    (polyEvalInt (actBranchWeight f00 i00 f01 i01 m0.val) t *
     polyEvalInt (actBranchWeight f10 i10 f11 i11 m1.val) t *
     polyEvalInt (actBranchWeight f20 i20 f21 i21 m2.val) t) *
    (u * polyEvalInt (d3InteriorI m0.val m1.val m2.val) t -
     polyEvalInt (d3InteriorIv m0.val m1.val m2.val) t -
     (∑ j : Fin 15, nu j *
       (((if pairCode m1.val m2.val = d3PairA j ∧ sB0 = d3PairB j then (1 : ℝ) else 0) -
         (if pairCode m1.val m2.val = d3PairB j ∧ sB0 = d3PairA j then (1 : ℝ) else 0)) +
        ((if pairCode m0.val m2.val = d3PairA j ∧ sB1 = d3PairB j then (1 : ℝ) else 0) -
         (if pairCode m0.val m2.val = d3PairB j ∧ sB1 = d3PairA j then (1 : ℝ) else 0)) +
        ((if pairCode m0.val m1.val = d3PairA j ∧ sB2 = d3PairB j then (1 : ℝ) else 0) -
         (if pairCode m0.val m1.val = d3PairB j ∧ sB2 = d3PairA j then (1 : ℝ) else 0)))) *
     polyEvalInt (d3InteriorI m0.val m1.val m2.val) t)
  have hstep2 : ∀ (m0 m1 m2 : Fin 3) (cur : Row17),
      let w0 := actBWFast f00 i00 f01 i01 m0.val
      let w1 := actBWFast f10 i10 f11 i11 m1.val
      let w01 := polyMulFast w0 w1
      rowEvalReal
        (let w2 := actBWFast f20 i20 f21 i21 m2.val
         if w2.isEmpty then cur else
         let w := polyMulFast w01 w2
         let termZ := polyShift c (polyMulFast w (d3IntIFast m0.val m1.val m2.val))
         let termZv := polyShift c (polyMulFast w (d3IntIvFast m0.val m1.val m2.val))
         let d1 := cur.pD.addSideDiff (pairCode m1.val m2.val) sB0 termZ
         let d2 := d1.addSideDiff (pairCode m0.val m2.val) sB1 termZ
         let d3 := d2.addSideDiff (pairCode m0.val m1.val) sB2 termZ
         { pZ := polyAdd cur.pZ termZ, pZv := polyAdd cur.pZv termZv, pD := d3 }) t u nu =
      rowEvalReal cur t u nu + t ^ c * term m0 m1 m2 := by
    intro m0 m1 m2 cur
    dsimp only [term]
    rw [heq0 m0, heq1 m1, heq2 m2]
    by_cases h2 : (actBranchWeight f20 i20 f21 i21 m2.val).isEmpty = true
    · rw [List.isEmpty_iff.mp h2]; simp only [List.isEmpty_nil, ↓reduceIte, polyEvalInt_nil]; ring
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    dsimp only [rowEvalReal]
    rw [polyEvalInt_add, polyEvalInt_add, sum_addSideDiff, sum_addSideDiff, sum_addSideDiff,
        polyEvalInt_shift, polyEvalInt_shift]
    simp only [polyEvalInt_mulFast]
    rw [d3IntIFast_eq m0 m1 m2, d3IntIvFast_eq m0 m1 m2]
    have hsum3 :
        ∑ j : Fin 15, nu j *
          (((if pairCode m1.val m2.val = d3PairA j ∧ sB0 = d3PairB j then (1 : ℝ) else 0) -
            (if pairCode m1.val m2.val = d3PairB j ∧ sB0 = d3PairA j then (1 : ℝ) else 0)) +
           ((if pairCode m0.val m2.val = d3PairA j ∧ sB1 = d3PairB j then (1 : ℝ) else 0) -
            (if pairCode m0.val m2.val = d3PairB j ∧ sB1 = d3PairA j then (1 : ℝ) else 0)) +
           ((if pairCode m0.val m1.val = d3PairA j ∧ sB2 = d3PairB j then (1 : ℝ) else 0) -
            (if pairCode m0.val m1.val = d3PairB j ∧ sB2 = d3PairA j then (1 : ℝ) else 0))) =
        (∑ j : Fin 15, nu j *
          ((if pairCode m1.val m2.val = d3PairA j ∧ sB0 = d3PairB j then (1 : ℝ) else 0) -
           (if pairCode m1.val m2.val = d3PairB j ∧ sB0 = d3PairA j then (1 : ℝ) else 0))) +
        (∑ j : Fin 15, nu j *
          ((if pairCode m0.val m2.val = d3PairA j ∧ sB1 = d3PairB j then (1 : ℝ) else 0) -
           (if pairCode m0.val m2.val = d3PairB j ∧ sB1 = d3PairA j then (1 : ℝ) else 0))) +
        (∑ j : Fin 15, nu j *
          ((if pairCode m0.val m1.val = d3PairA j ∧ sB2 = d3PairB j then (1 : ℝ) else 0) -
           (if pairCode m0.val m1.val = d3PairB j ∧ sB2 = d3PairA j then (1 : ℝ) else 0))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum3]
    ring
  have hstep1 : ∀ (m0 m1 : Fin 3) (cur : Row17),
      let w0 := actBWFast f00 i00 f01 i01 m0.val
      rowEvalReal
        (let w1 := actBWFast f10 i10 f11 i11 m1.val
         if w1.isEmpty then cur else
         let w01 := polyMulFast w0 w1
         ([0, 1, 2]).foldl (fun a2 m2 =>
           let w2 := actBWFast f20 i20 f21 i21 m2
           if w2.isEmpty then a2 else
           let w := polyMulFast w01 w2
           let termZ := polyShift c (polyMulFast w (d3IntIFast m0.val m1.val m2))
           let termZv := polyShift c (polyMulFast w (d3IntIvFast m0.val m1.val m2))
           let d1 := a2.pD.addSideDiff (pairCode m1.val m2) sB0 termZ
           let d2 := d1.addSideDiff (pairCode m0.val m2) sB1 termZ
           let d3 := d2.addSideDiff (pairCode m0.val m1.val) sB2 termZ
           { pZ := polyAdd a2.pZ termZ, pZv := polyAdd a2.pZv termZv, pD := d3 }) cur) t u nu =
      rowEvalReal cur t u nu + t ^ c * ∑ m2 : Fin 3, term m0 m1 m2 := by
    intro m0 m1 cur
    by_cases h1 : (actBWFast f10 i10 f11 i11 m1.val).isEmpty = true
    · simp only [h1, ↓reduceIte]
      have hnil : actBranchWeight f10 i10 f11 i11 m1.val = [] := by
        rw [← heq1 m1]; exact List.isEmpty_iff.mp h1
      have hzero : ∑ m2 : Fin 3, term m0 m1 m2 = 0 :=
        Finset.sum_eq_zero fun m2 _ => by dsimp only [term]; rw [hnil, polyEvalInt_nil]; ring
      rw [hzero, mul_zero, add_zero]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, Fin.sum_univ_three]
      have h2 := hstep2 m0 m1 2
      have h1' := hstep2 m0 m1 1
      have h0 := hstep2 m0 m1 0
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h2 h1' h0
      rw [h2, h1', h0]
      ring
  have hstep0 : ∀ (m0 : Fin 3) (cur : Row17),
      rowEvalReal
        (let w0 := actBWFast f00 i00 f01 i01 m0.val
         if w0.isEmpty then cur else
         ([0, 1, 2]).foldl (fun a1 m1 =>
           let w1 := actBWFast f10 i10 f11 i11 m1
           if w1.isEmpty then a1 else
           let w01 := polyMulFast w0 w1
           ([0, 1, 2]).foldl (fun a2 m2 =>
             let w2 := actBWFast f20 i20 f21 i21 m2
             if w2.isEmpty then a2 else
             let w := polyMulFast w01 w2
             let termZ := polyShift c (polyMulFast w (d3IntIFast m0.val m1 m2))
             let termZv := polyShift c (polyMulFast w (d3IntIvFast m0.val m1 m2))
             let d1 := a2.pD.addSideDiff (pairCode m1 m2) sB0 termZ
             let d2 := d1.addSideDiff (pairCode m0.val m2) sB1 termZ
             let d3 := d2.addSideDiff (pairCode m0.val m1) sB2 termZ
             { pZ := polyAdd a2.pZ termZ, pZv := polyAdd a2.pZv termZv, pD := d3 }) a1) cur) t u nu =
      rowEvalReal cur t u nu + t ^ c * ∑ m1 : Fin 3, ∑ m2 : Fin 3, term m0 m1 m2 := by
    intro m0 cur
    by_cases h0 : (actBWFast f00 i00 f01 i01 m0.val).isEmpty = true
    · simp only [h0, ↓reduceIte]
      have hnil : actBranchWeight f00 i00 f01 i01 m0.val = [] := by
        rw [← heq0 m0]; exact List.isEmpty_iff.mp h0
      have hzero : ∑ m1 : Fin 3, ∑ m2 : Fin 3, term m0 m1 m2 = 0 :=
        Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun m2 _ => by
          dsimp only [term]; rw [hnil, polyEvalInt_nil]; ring
      rw [hzero, mul_zero, add_zero]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
      have h2 := hstep1 m0 2
      have h1 := hstep1 m0 1
      have h0' := hstep1 m0 0
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h2 h1 h0'
      rw [h2, h1, h0']
      simp only [Fin.sum_univ_three]
      ring
  rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  have h2 := hstep0 2
  have h1 := hstep0 1
  have h0 := hstep0 0
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h2 h1 h0
  rw [h2, h1, h0, rowEvalReal_default, zero_add]
  change t ^ c * ∑ m1 : Fin 3, ∑ m2 : Fin 3, term 0 m1 m2 +
      t ^ c * ∑ m1 : Fin 3, ∑ m2 : Fin 3, term 1 m1 m2 +
      t ^ c * ∑ m1 : Fin 3, ∑ m2 : Fin 3, term 2 m1 m2 =
    t ^ c * ∑ m0 : Fin 3, ∑ m1 : Fin 3, ∑ m2 : Fin 3, term m0 m1 m2
  simp only [Fin.sum_univ_three]
  ring

/-- Real evaluation of `addActiveContribution` as a sum over `m : Fin 3 → Fin 3`. -/
private theorem rowEvalReal_addActiveContribution (Fmask Emask isoMask Lmask cov c : ℕ)
    (t u : ℝ) (nu : Fin 15 → ℝ)
    (hiso : ∀ l : Fin 12, isoMask.testBit l.val = (FOfMask Fmask l && decide (leafAdjMask Emask l.val = 0)))
    (hcov : ∀ k : Fin 12, cov.testBit k.val = (coveredMask ((List.range 12).map (leafAdjMask Emask)) Lmask).testBit k.val)
    (hc : c = leafCard (FOfMask Lmask)) :
    rowEvalReal (addActiveContribution Fmask
      (((isoMask >>> 0) &&& 1) + ((isoMask >>> 1) &&& 1))
      (((isoMask >>> 2) &&& 1) + ((isoMask >>> 3) &&& 1))
      (((isoMask >>> 4) &&& 1) + ((isoMask >>> 5) &&& 1))
      (((isoMask >>> 6) &&& 1) + ((isoMask >>> 7) &&& 1))
      (((isoMask >>> 8) &&& 1) + ((isoMask >>> 9) &&& 1))
      (((isoMask >>> 10) &&& 1) + ((isoMask >>> 11) &&& 1))
      Lmask cov c) t u nu =
      t ^ (leafCard (FOfMask Lmask)) *
        ∑ m : Fin 3 → Fin 3,
          (∏ i : Fin 3, polyEvalInt (actBranchWeight
              (leafFreeW (FOfMask Lmask) i 0)
              ((if isoMask.testBit (leafIdx i 0 0).val then 1 else 0) + (if isoMask.testBit (leafIdx i 0 1).val then 1 else 0))
              (leafFreeW (FOfMask Lmask) i 1)
              ((if isoMask.testBit (leafIdx i 1 0).val then 1 else 0) + (if isoMask.testBit (leafIdx i 1 1).val then 1 else 0))
              (m i).val) t) *
          (u * polyEvalInt (d3InteriorI (m 0).val (m 1).val (m 2).val) t -
           polyEvalInt (d3InteriorIv (m 0).val (m 1).val (m 2).val) t -
           (∑ j : Fin 15, nu j *
             ∑ i : Fin 3,
               ((if pairCode (m (if i = 0 then 1 else 0)).val (m (if i = 2 then 1 else 2)).val = d3PairA j ∧
                    leafSideB (FOfMask Fmask) (EOfMask Emask) (FOfMask Lmask) i = d3PairB j then (1 : ℝ) else 0) -
                (if pairCode (m (if i = 0 then 1 else 0)).val (m (if i = 2 then 1 else 2)).val = d3PairB j ∧
                    leafSideB (FOfMask Fmask) (EOfMask Emask) (FOfMask Lmask) i = d3PairA j then (1 : ℝ) else 0))) *
           polyEvalInt (d3InteriorI (m 0).val (m 1).val (m 2).val) t) := by
  have _ := hiso
  have hcov_eq : cov &&& 4095 = coveredMask ((List.range 12).map (leafAdjMask Emask)) Lmask &&& 4095 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hk : k < 12
    · rw [hcov ⟨k, hk⟩]
    · have h4 : (4095 : ℕ).testBit k = false := Nat.testBit_lt_two_pow (by
        calc 4095 < 2 ^ 12 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega))
      simp [h4]
  have hbit2_lt : ∀ a b : ℕ, ((isoMask >>> a) &&& 1) + ((isoMask >>> b) &&& 1) < 3 := by
    intro a b
    have h1 : (isoMask >>> a) &&& 1 ≤ 1 := Nat.and_le_right
    have h2 : (isoMask >>> b) &&& 1 ≤ 1 := Nat.and_le_right
    omega
  have hfree : ∀ (i : Fin 3) (j : Fin 2),
      (((Lmask >>> (4 * i.val + 2 * j.val)) &&& 3) == 0) = leafFreeW (FOfMask Lmask) i j := by
    intro i j
    unfold leafFreeW
    rw [FOfMask_eq_testBit, FOfMask_eq_testBit]
    dsimp [leafIdx]
    have h2 : ∀ (x : ℕ), ((x &&& 3) == 0) = (!(x.testBit 0) && !(x.testBit 1)) := by
      intro x
      have hlt : x &&& 3 < 4 := by have : x &&& 3 ≤ 3 := Nat.and_le_right; omega
      have h0 : x.testBit 0 = (x &&& 3).testBit 0 := by
        have hb : (3 : ℕ).testBit 0 = true := by decide
        rw [Nat.testBit_and, hb, Bool.and_true]
      have h1 : x.testBit 1 = (x &&& 3).testBit 1 := by
        have hb : (3 : ℕ).testBit 1 = true := by decide
        rw [Nat.testBit_and, hb, Bool.and_true]
      rw [h0, h1]
      generalize x &&& 3 = y at hlt ⊢
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl <;> decide
    have hs := h2 (Lmask >>> (4 * i.val + 2 * j.val))
    simpa [Nat.testBit_shiftRight, add_zero] using hs
  have hiso_cnt : ∀ (i : Fin 3) (j : Fin 2),
      ((isoMask >>> (4 * i.val + 2 * j.val)) &&& 1) + ((isoMask >>> (4 * i.val + 2 * j.val + 1)) &&& 1) =
        (if isoMask.testBit (leafIdx i j 0).val then 1 else 0) +
        (if isoMask.testBit (leafIdx i j 1).val then 1 else 0) := by
    intro i j
    have h0 : 4 * i.val + 2 * j.val = (leafIdx i j 0).val := by simp [leafIdx]
    have h1 : 4 * i.val + 2 * j.val + 1 = (leafIdx i j 1).val := by simp [leafIdx]
    rw [h1, h0, and_one_eq_ite_testBit, and_one_eq_ite_testBit]
  have hsum27 : ∀ f : (Fin 3 → Fin 3) → ℝ,
      ∑ m : Fin 3 → Fin 3, f m =
        ∑ m0 : Fin 3, ∑ m1 : Fin 3, ∑ m2 : Fin 3,
          f (fun i => match i.val with | 0 => m0 | 1 => m1 | _ => m2) := by
    intro f
    let e : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) :=
      { toFun := fun ⟨m0, m1, m2⟩ i => match i.val with | 0 => m0 | 1 => m1 | _ => m2
        invFun := fun m => (m 0, m 1, m 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun m => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]
  have hs0 : sideBOfUncov (Fmask &&& (4095 - (coveredMask ((List.range 12).map (leafAdjMask Emask)) Lmask &&& 4095))) 0 =
      leafSideB (FOfMask Fmask) (EOfMask Emask) (FOfMask Lmask) 0 := sideBOfUncov_eq Fmask Emask Lmask 0
  have hs1 : sideBOfUncov (Fmask &&& (4095 - (coveredMask ((List.range 12).map (leafAdjMask Emask)) Lmask &&& 4095))) 1 =
      leafSideB (FOfMask Fmask) (EOfMask Emask) (FOfMask Lmask) 1 := sideBOfUncov_eq Fmask Emask Lmask 1
  have hs2 : sideBOfUncov (Fmask &&& (4095 - (coveredMask ((List.range 12).map (leafAdjMask Emask)) Lmask &&& 4095))) 2 =
      leafSideB (FOfMask Fmask) (EOfMask Emask) (FOfMask Lmask) 2 := sideBOfUncov_eq Fmask Emask Lmask 2
  have hf00 : (((Lmask >>> 0) &&& 3) == 0) = leafFreeW (FOfMask Lmask) 0 0 := hfree 0 0
  have hf01 : (((Lmask >>> 2) &&& 3) == 0) = leafFreeW (FOfMask Lmask) 0 1 := hfree 0 1
  have hf10 : (((Lmask >>> 4) &&& 3) == 0) = leafFreeW (FOfMask Lmask) 1 0 := hfree 1 0
  have hf11 : (((Lmask >>> 6) &&& 3) == 0) = leafFreeW (FOfMask Lmask) 1 1 := hfree 1 1
  have hf20 : (((Lmask >>> 8) &&& 3) == 0) = leafFreeW (FOfMask Lmask) 2 0 := hfree 2 0
  have hf21 : (((Lmask >>> 10) &&& 3) == 0) = leafFreeW (FOfMask Lmask) 2 1 := hfree 2 1
  have hi00 : ((isoMask >>> 0) &&& 1) + ((isoMask >>> 1) &&& 1) =
      (if isoMask.testBit (leafIdx 0 0 0).val then 1 else 0) + (if isoMask.testBit (leafIdx 0 0 1).val then 1 else 0) := hiso_cnt 0 0
  have hi01 : ((isoMask >>> 2) &&& 1) + ((isoMask >>> 3) &&& 1) =
      (if isoMask.testBit (leafIdx 0 1 0).val then 1 else 0) + (if isoMask.testBit (leafIdx 0 1 1).val then 1 else 0) := hiso_cnt 0 1
  have hi10 : ((isoMask >>> 4) &&& 1) + ((isoMask >>> 5) &&& 1) =
      (if isoMask.testBit (leafIdx 1 0 0).val then 1 else 0) + (if isoMask.testBit (leafIdx 1 0 1).val then 1 else 0) := hiso_cnt 1 0
  have hi11 : ((isoMask >>> 6) &&& 1) + ((isoMask >>> 7) &&& 1) =
      (if isoMask.testBit (leafIdx 1 1 0).val then 1 else 0) + (if isoMask.testBit (leafIdx 1 1 1).val then 1 else 0) := hiso_cnt 1 1
  have hi20 : ((isoMask >>> 8) &&& 1) + ((isoMask >>> 9) &&& 1) =
      (if isoMask.testBit (leafIdx 2 0 0).val then 1 else 0) + (if isoMask.testBit (leafIdx 2 0 1).val then 1 else 0) := hiso_cnt 2 0
  have hi21 : ((isoMask >>> 10) &&& 1) + ((isoMask >>> 11) &&& 1) =
      (if isoMask.testBit (leafIdx 2 1 0).val then 1 else 0) + (if isoMask.testBit (leafIdx 2 1 1).val then 1 else 0) := hiso_cnt 2 1
  unfold addActiveContribution
  dsimp only
  rw [rowEvalReal_fold27 _ _ _ _ _ _ _ _ _ _ _ _ _ (hbit2_lt 0 1) (hbit2_lt 2 3) (hbit2_lt 4 5)
      (hbit2_lt 6 7) (hbit2_lt 8 9) (hbit2_lt 10 11),
      hcov_eq, hc, hs0, hs1, hs2,
      hf00, hf01, hf10, hf11, hf20, hf21, hi00, hi01, hi10, hi11, hi20, hi21, hsum27]
  congr 1
  refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => ?_
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, ↓reduceIte, Fin.isValue]
  rfl

/-- `w`-pair isolated-subset sum identity for a single `w`-vertex `(i, j)`. -/
private theorem iso_wpair_sum (a0 a1 iso0 iso1 : Bool)
    (hdisj0 : a0 = true → iso0 = false) (hdisj1 : a1 = true → iso1 = false) (t : ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Bool × Bool =>
        (p.1 = true → iso0 = true) ∧ (p.2 = true → iso1 = true) ∧
        (!(a0 || p.1) && !(a1 || p.2)) = true),
      t ^ ((if p.1 then 1 else 0) + (if p.2 then 1 else 0))) =
      polyEvalInt (wStayPoly (!a0 && !a1)) t ∧
    (∑ p ∈ Finset.univ.filter (fun p : Bool × Bool =>
        (p.1 = true → iso0 = true) ∧ (p.2 = true → iso1 = true) ∧
        (!(a0 || p.1) && !(a1 || p.2)) = false),
      t ^ ((if p.1 then 1 else 0) + (if p.2 then 1 else 0))) =
      polyEvalInt (wKillPoly (!a0 && !a1) ((if iso0 then 1 else 0) + (if iso1 then 1 else 0))) t := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases a0 <;> cases a1 <;> cases iso0 <;> cases iso1 <;>
    simp_all [wStayPoly, wKillPoly, polyEvalInt, Finset.sum_range_succ] <;>
    try ring

/-- Branch-level isolated-subset sum identity for a single branch `i : Fin 3`. -/
private theorem iso_branch_sum (Fmask Emask : ℕ) (La : Fin 12 → Bool)
    (hLa : ∀ l : Fin 12, La l = true → FOfMask Fmask l = true ∧ leafAdjMask Emask l.val ≠ 0)
    (isoMask : ℕ)
    (hiso : ∀ l : Fin 12, isoMask.testBit l.val = (FOfMask Fmask l && decide (leafAdjMask Emask l.val = 0)))
    (i : Fin 3) (m : Fin 3) (t : ℝ) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin 2 → Fin 2 → Bool =>
        (∀ j k, b j k = true → isoMask.testBit (leafIdx i j k).val = true) ∧
        ((if (!(La (leafIdx i 0 0) || b 0 0) && !(La (leafIdx i 0 1) || b 0 1)) then 1 else 0) +
         (if (!(La (leafIdx i 1 0) || b 1 0) && !(La (leafIdx i 1 1) || b 1 1)) then 1 else 0)) = m.val),
      t ^ (∑ j : Fin 2, ((if b j 0 then 1 else 0) + (if b j 1 then 1 else 0)))) =
    polyEvalInt (actBranchWeight
      (leafFreeW La i 0)
      ((if isoMask.testBit (leafIdx i 0 0).val then 1 else 0) + (if isoMask.testBit (leafIdx i 0 1).val then 1 else 0))
      (leafFreeW La i 1)
      ((if isoMask.testBit (leafIdx i 1 0).val then 1 else 0) + (if isoMask.testBit (leafIdx i 1 1).val then 1 else 0))
      m.val) t := by
  have hdisj : ∀ j k, La (leafIdx i j k) = true → isoMask.testBit (leafIdx i j k).val = false := by
    intro j k hL
    rw [hiso]
    have hne := (hLa _ hL).2
    simp [hne]
  have hw0 := iso_wpair_sum (La (leafIdx i 0 0)) (La (leafIdx i 0 1))
    (isoMask.testBit (leafIdx i 0 0).val) (isoMask.testBit (leafIdx i 0 1).val)
    (hdisj 0 0) (hdisj 0 1) t
  have hw1 := iso_wpair_sum (La (leafIdx i 1 0)) (La (leafIdx i 1 1))
    (isoMask.testBit (leafIdx i 1 0).val) (isoMask.testBit (leafIdx i 1 1).val)
    (hdisj 1 0) (hdisj 1 1) t
  let e : ((Bool × Bool) × (Bool × Bool)) ≃ (Fin 2 → Fin 2 → Bool) :=
    { toFun := fun ⟨p0, p1⟩ j k => match j.val, k.val with
        | 0, 0 => p0.1 | 0, _ => p0.2
        | _, 0 => p1.1 | _, _ => p1.2
      invFun := fun b => ((b 0 0, b 0 1), (b 1 0, b 1 1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun b => by ext j k; fin_cases j <;> fin_cases k <;> rfl }
  rw [Finset.sum_filter]
  have hrew :
      (∑ b : Fin 2 → Fin 2 → Bool,
        if ((∀ j k, b j k = true → isoMask.testBit (leafIdx i j k).val = true) ∧
            ((if (!(La (leafIdx i 0 0) || b 0 0) && !(La (leafIdx i 0 1) || b 0 1)) then 1 else 0) +
             (if (!(La (leafIdx i 1 0) || b 1 0) && !(La (leafIdx i 1 1) || b 1 1)) then 1 else 0)) = m.val)
        then t ^ (∑ j : Fin 2, ((if b j 0 then 1 else 0) + (if b j 1 then 1 else 0))) else 0) =
      ∑ p0 : Bool × Bool, ∑ p1 : Bool × Bool,
        if (((p0.1 = true → isoMask.testBit (leafIdx i 0 0).val = true) ∧
             (p0.2 = true → isoMask.testBit (leafIdx i 0 1).val = true)) ∧
            ((p1.1 = true → isoMask.testBit (leafIdx i 1 0).val = true) ∧
             (p1.2 = true → isoMask.testBit (leafIdx i 1 1).val = true)) ∧
            ((if (!(La (leafIdx i 0 0) || p0.1) && !(La (leafIdx i 0 1) || p0.2)) then 1 else 0) +
             (if (!(La (leafIdx i 1 0) || p1.1) && !(La (leafIdx i 1 1) || p1.2)) then 1 else 0)) = m.val)
        then t ^ ((if p0.1 then 1 else 0) + (if p0.2 then 1 else 0)) *
             t ^ ((if p1.1 then 1 else 0) + (if p1.2 then 1 else 0)) else 0 := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p0 _ => Finset.sum_congr rfl fun p1 _ => ?_
    have hiff :
        ((∀ j k, e (p0, p1) j k = true → isoMask.testBit (leafIdx i j k).val = true)) ↔
        (((p0.1 = true → isoMask.testBit (leafIdx i 0 0).val = true) ∧
          (p0.2 = true → isoMask.testBit (leafIdx i 0 1).val = true)) ∧
         ((p1.1 = true → isoMask.testBit (leafIdx i 1 0).val = true) ∧
          (p1.2 = true → isoMask.testBit (leafIdx i 1 1).val = true))) := by
      constructor
      · intro h; exact ⟨⟨h 0 0, h 0 1⟩, ⟨h 1 0, h 1 1⟩⟩
      · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩ j k; fin_cases j <;> fin_cases k <;> assumption
    simp only [hiff]
    simp only [Fin.sum_univ_two, pow_add, e, Equiv.coe_fn_mk, Fin.isValue, Fin.val_zero, Fin.val_one, and_assoc]
  rw [hrew]
  -- Abstract algebraic helper for matching product of two filtered indicators
  have hprod0 : ∀ (P0 P1 : Prop) [Decidable P0] [Decidable P1] (b0 b1 : Bool) (x0 x1 : ℝ),
      (if P0 ∧ P1 ∧ ((if b0 = true then 1 else 0) + (if b1 = true then 1 else 0)) = 0 then x0 * x1 else 0) =
      (if P0 ∧ b0 = false then x0 else 0) * (if P1 ∧ b1 = false then x1 else 0) := by
    intro P0 P1 _ _ b0 b1 x0 x1
    cases b0 <;> cases b1 <;> by_cases h0 : P0 <;> by_cases h1 : P1 <;> simp [h0, h1]
  have hprod1 : ∀ (P0 P1 : Prop) [Decidable P0] [Decidable P1] (b0 b1 : Bool) (x0 x1 : ℝ),
      (if P0 ∧ P1 ∧ ((if b0 = true then 1 else 0) + (if b1 = true then 1 else 0)) = 1 then x0 * x1 else 0) =
      (if P0 ∧ b0 = true then x0 else 0) * (if P1 ∧ b1 = false then x1 else 0) +
      (if P0 ∧ b0 = false then x0 else 0) * (if P1 ∧ b1 = true then x1 else 0) := by
    intro P0 P1 _ _ b0 b1 x0 x1
    cases b0 <;> cases b1 <;> by_cases h0 : P0 <;> by_cases h1 : P1 <;> simp [h0, h1]
  have hprod2 : ∀ (P0 P1 : Prop) [Decidable P0] [Decidable P1] (b0 b1 : Bool) (x0 x1 : ℝ),
      (if P0 ∧ P1 ∧ ((if b0 = true then 1 else 0) + (if b1 = true then 1 else 0)) = 2 then x0 * x1 else 0) =
      (if P0 ∧ b0 = true then x0 else 0) * (if P1 ∧ b1 = true then x1 else 0) := by
    intro P0 P1 _ _ b0 b1 x0 x1
    cases b0 <;> cases b1 <;> by_cases h0 : P0 <;> by_cases h1 : P1 <;> simp [h0, h1]
  -- Split `m = 0, 1, 2` and factor `∑ p0 ∑ p1` into products of `hw0`, `hw1`
  fin_cases m
  · -- m = 0: both w0 and w1 false
    simp only [Fin.isValue, actBranchWeight, leafFreeW]
    rw [polyEvalInt_mul, ← hw0.2, ← hw1.2, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p0 _ => Finset.sum_congr rfl fun p1 _ => ?_
    simpa only [and_assoc] using hprod0
      ((p0.1 = true → isoMask.testBit (leafIdx i 0 0).val = true) ∧ (p0.2 = true → isoMask.testBit (leafIdx i 0 1).val = true))
      ((p1.1 = true → isoMask.testBit (leafIdx i 1 0).val = true) ∧ (p1.2 = true → isoMask.testBit (leafIdx i 1 1).val = true))
      (!(La (leafIdx i 0 0) || p0.1) && !(La (leafIdx i 0 1) || p0.2))
      (!(La (leafIdx i 1 0) || p1.1) && !(La (leafIdx i 1 1) || p1.2))
      (t ^ ((if p0.1 then 1 else 0) + (if p0.2 then 1 else 0)))
      (t ^ ((if p1.1 then 1 else 0) + (if p1.2 then 1 else 0)))
  · -- m = 1: (true, false) or (false, true)
    simp only [Fin.isValue, actBranchWeight, leafFreeW]
    rw [polyEvalInt_add, polyEvalInt_mul, polyEvalInt_mul,
        ← hw0.1, ← hw0.2, ← hw1.1, ← hw1.2,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p0 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    simpa only [and_assoc] using hprod1
      ((p0.1 = true → isoMask.testBit (leafIdx i 0 0).val = true) ∧ (p0.2 = true → isoMask.testBit (leafIdx i 0 1).val = true))
      ((p1.1 = true → isoMask.testBit (leafIdx i 1 0).val = true) ∧ (p1.2 = true → isoMask.testBit (leafIdx i 1 1).val = true))
      (!(La (leafIdx i 0 0) || p0.1) && !(La (leafIdx i 0 1) || p0.2))
      (!(La (leafIdx i 1 0) || p1.1) && !(La (leafIdx i 1 1) || p1.2))
      (t ^ ((if p0.1 then 1 else 0) + (if p0.2 then 1 else 0)))
      (t ^ ((if p1.1 then 1 else 0) + (if p1.2 then 1 else 0)))
  · -- m = 2: both w0 and w1 true
    simp only [Fin.isValue, actBranchWeight, leafFreeW]
    rw [polyEvalInt_mul, ← hw0.1, ← hw1.1, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p0 _ => Finset.sum_congr rfl fun p1 _ => ?_
    simpa only [and_assoc] using hprod2
      ((p0.1 = true → isoMask.testBit (leafIdx i 0 0).val = true) ∧ (p0.2 = true → isoMask.testBit (leafIdx i 0 1).val = true))
      ((p1.1 = true → isoMask.testBit (leafIdx i 1 0).val = true) ∧ (p1.2 = true → isoMask.testBit (leafIdx i 1 1).val = true))
      (!(La (leafIdx i 0 0) || p0.1) && !(La (leafIdx i 0 1) || p0.2))
      (!(La (leafIdx i 1 0) || p1.1) && !(La (leafIdx i 1 1) || p1.2))
      (t ^ ((if p0.1 then 1 else 0) + (if p0.2 then 1 else 0)))
      (t ^ ((if p1.1 then 1 else 0) + (if p1.2 then 1 else 0)))

/-- For fixed valid active subset `La`, summing the `configSlackReal` summand over all isolated
subsets `Li` equals the `addActiveContribution` increment for `La`. -/
private theorem sum_iso_eq_active_term (Fmask Emask isoMask Lmask : ℕ)
    (hLmask : ∀ l : Fin 12, FOfMask Lmask l = true → FOfMask Fmask l = true ∧ leafAdjMask Emask l.val ≠ 0)
    (hiso : ∀ l : Fin 12, isoMask.testBit l.val = (FOfMask Fmask l && decide (leafAdjMask Emask l.val = 0)))
    (t u : ℝ) (nu : Fin 15 → ℝ) :
    (∑ Li ∈ Finset.univ.filter (fun Li : Fin 12 → Bool =>
        ∀ l : Fin 12, Li l = true → isoMask.testBit l.val = true),
      let L : Fin 12 → Bool := fun l => FOfMask Lmask l || Li l
      t ^ (leafCard L) *
        let im := polyEvalInt (d3InteriorI (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t
        let iv := polyEvalInt (d3InteriorIv (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t
        (u * im - iv - (∑ j : Fin 15, nu j * leafEdgeDiff (FOfMask Fmask) (EOfMask Emask) L j) * im)) =
    t ^ (leafCard (FOfMask Lmask)) *
      ∑ m : Fin 3 → Fin 3,
        (∏ i : Fin 3, polyEvalInt (actBranchWeight
            (leafFreeW (FOfMask Lmask) i 0)
            ((if isoMask.testBit (leafIdx i 0 0).val then 1 else 0) + (if isoMask.testBit (leafIdx i 0 1).val then 1 else 0))
            (leafFreeW (FOfMask Lmask) i 1)
            ((if isoMask.testBit (leafIdx i 1 0).val then 1 else 0) + (if isoMask.testBit (leafIdx i 1 1).val then 1 else 0))
            (m i).val) t) *
        (u * polyEvalInt (d3InteriorI (m 0).val (m 1).val (m 2).val) t -
         polyEvalInt (d3InteriorIv (m 0).val (m 1).val (m 2).val) t -
         (∑ j : Fin 15, nu j *
           ∑ i : Fin 3,
             ((if pairCode (m (if i = 0 then 1 else 0)).val (m (if i = 2 then 1 else 2)).val = d3PairA j ∧
                  leafSideB (FOfMask Fmask) (EOfMask Emask) (FOfMask Lmask) i = d3PairB j then (1 : ℝ) else 0) -
              (if pairCode (m (if i = 0 then 1 else 0)).val (m (if i = 2 then 1 else 2)).val = d3PairB j ∧
                  leafSideB (FOfMask Fmask) (EOfMask Emask) (FOfMask Lmask) i = d3PairA j then (1 : ℝ) else 0))) *
         polyEvalInt (d3InteriorI (m 0).val (m 1).val (m 2).val) t) := by
  let La := FOfMask Lmask
  have hsideB_eq : ∀ Li : Fin 12 → Bool,
      (∀ l : Fin 12, Li l = true → isoMask.testBit l.val = true) →
      ∀ i : Fin 3, leafSideB (FOfMask Fmask) (EOfMask Emask) (fun l => La l || Li l) i =
        leafSideB (FOfMask Fmask) (EOfMask Emask) La i := by
    intro Li hLi i
    have hunc : ∀ l : Fin 12,
        leafUncovered (FOfMask Fmask) (EOfMask Emask) (fun l' => La l' || Li l') l =
        leafUncovered (FOfMask Fmask) (EOfMask Emask) La l := by
      intro l
      unfold leafUncovered
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro h l'
        have := h l'
        cases he : EOfMask Emask l l' <;> cases ha : La l' <;> simp_all
      · intro h l'
        have := h l'
        cases he : EOfMask Emask l l'
        · simp
        · cases hi : Li l'
          · simpa [he] using this
          · exfalso
            have hbi := hLi l' hi
            rw [hiso, Bool.and_eq_true, decide_eq_true_eq] at hbi
            have hfalse := (leafAdjMask_eq_zero_iff Emask l').mp hbi.2 l
            rw [EOfMask_symm] at he
            simp [hfalse] at he
    unfold leafSideB leafUncovW
    rw [hunc, hunc, hunc, hunc]
  have hcard_add : ∀ Li : Fin 12 → Bool,
      (∀ l : Fin 12, Li l = true → isoMask.testBit l.val = true) →
      leafCard (fun l => La l || Li l) = leafCard La + leafCard Li := by
    intro Li hLi
    unfold leafCard
    have hdisj : Disjoint (Finset.univ.filter fun l : Fin 12 => La l = true)
                          (Finset.univ.filter fun l : Fin 12 => Li l = true) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      rw [Finset.mem_filter] at h1 h2
      have hne := (hLmask l h1.2).2
      have hbi := hLi l h2.2
      rw [hiso, Bool.and_eq_true, decide_eq_true_eq] at hbi
      exact hne hbi.2
    have hunion :
        (Finset.univ.filter fun l : Fin 12 => (La l || Li l) = true) =
        (Finset.univ.filter fun l : Fin 12 => La l = true) ∪
        (Finset.univ.filter fun l : Fin 12 => Li l = true) := by
      ext l; simp [Bool.or_eq_true]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Partition `Li` by `m : Fin 3 → Fin 3` where `m i = leafBranchM (La || Li) i`
  have hpart :
      (∑ Li ∈ Finset.univ.filter (fun Li : Fin 12 → Bool =>
          ∀ l : Fin 12, Li l = true → isoMask.testBit l.val = true),
        t ^ (leafCard (fun l => La l || Li l)) *
          let L := fun l => La l || Li l
          let im := polyEvalInt (d3InteriorI (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t
          let iv := polyEvalInt (d3InteriorIv (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t
          (u * im - iv - (∑ j : Fin 15, nu j * leafEdgeDiff (FOfMask Fmask) (EOfMask Emask) L j) * im)) =
      ∑ m : Fin 3 → Fin 3,
        (∑ Li ∈ Finset.univ.filter (fun Li : Fin 12 → Bool =>
            (∀ l : Fin 12, Li l = true → isoMask.testBit l.val = true) ∧
            ∀ i : Fin 3, leafBranchM (fun l => La l || Li l) i = (m i).val),
          t ^ (leafCard La) * t ^ (leafCard Li)) *
        (u * polyEvalInt (d3InteriorI (m 0).val (m 1).val (m 2).val) t -
         polyEvalInt (d3InteriorIv (m 0).val (m 1).val (m 2).val) t -
         (∑ j : Fin 15, nu j *
           ∑ i : Fin 3,
             ((if pairCode (m (if i = 0 then 1 else 0)).val (m (if i = 2 then 1 else 2)).val = d3PairA j ∧
                  leafSideB (FOfMask Fmask) (EOfMask Emask) La i = d3PairB j then (1 : ℝ) else 0) -
              (if pairCode (m (if i = 0 then 1 else 0)).val (m (if i = 2 then 1 else 2)).val = d3PairB j ∧
                  leafSideB (FOfMask Fmask) (EOfMask Emask) La i = d3PairA j then (1 : ℝ) else 0))) *
         polyEvalInt (d3InteriorI (m 0).val (m 1).val (m 2).val) t) := by
    have hlt3 : ∀ (L : Fin 12 → Bool) (i : Fin 3), leafBranchM L i < 3 := by
      intro L i; unfold leafBranchM; split_ifs <;> omega
    let fiber (Li : Fin 12 → Bool) : Fin 3 → Fin 3 :=
      fun i => ⟨leafBranchM (fun l => La l || Li l) i, hlt3 _ i⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fiber) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    have hfilt :
        (Finset.univ.filter (fun Li : Fin 12 → Bool =>
          ∀ l : Fin 12, Li l = true → isoMask.testBit l.val = true)).filter (fun Li => fiber Li = m) =
        Finset.univ.filter (fun Li : Fin 12 → Bool =>
          (∀ l : Fin 12, Li l = true → isoMask.testBit l.val = true) ∧
          ∀ i : Fin 3, leafBranchM (fun l => La l || Li l) i = (m i).val) := by
      ext Li
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber, funext_iff, Fin.ext_iff]
    rw [hfilt]
    refine Finset.sum_congr rfl fun Li hLi => ?_
    rw [Finset.mem_filter] at hLi
    rcases hLi.2 with ⟨hisoLi, hmEq⟩
    dsimp only
    rw [hcard_add Li hisoLi, pow_add, hmEq 0, hmEq 1, hmEq 2]
    have hdiff : ∀ j : Fin 15,
        leafEdgeDiff (FOfMask Fmask) (EOfMask Emask) (fun l => La l || Li l) j =
        ∑ i : Fin 3,
          ((if pairCode (m (if i = 0 then 1 else 0)).val (m (if i = 2 then 1 else 2)).val = d3PairA j ∧
               leafSideB (FOfMask Fmask) (EOfMask Emask) La i = d3PairB j then (1 : ℝ) else 0) -
           (if pairCode (m (if i = 0 then 1 else 0)).val (m (if i = 2 then 1 else 2)).val = d3PairB j ∧
               leafSideB (FOfMask Fmask) (EOfMask Emask) La i = d3PairA j then (1 : ℝ) else 0)) := by
      intro j
      unfold leafEdgeDiff
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsideB_eq Li hisoLi i]
      fin_cases i <;> simp [leafSideA, hmEq 0, hmEq 1, hmEq 2]
    simp_rw [hdiff]
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, mul_assoc]
  -- Factor `∑ Li` over the 3 branches `i : Fin 3` via `Fintype.piFinset` + `sum_piFinset_prod`
  let e12 : (Fin 3 → Fin 2 → Fin 2 → Bool) ≃ (Fin 12 → Bool) :=
    { toFun := fun f l => f (leafBranch l) (leafSub l) (leafBit l)
      invFun := fun Li i j k => Li (leafIdx i j k)
      left_inv := fun f => by ext i j k; simp [leafBranch_idx, leafSub_idx, leafBit_idx]
      right_inv := fun Li => by ext l; simp [leafIdx_inv] }
  have hcard_split : ∀ f : Fin 3 → Fin 2 → Fin 2 → Bool,
      leafCard (e12 f) = ∑ i : Fin 3, ∑ j : Fin 2, ((if f i j 0 then 1 else 0) + (if f i j 1 then 1 else 0)) := by
    intro f
    unfold leafCard
    let eidx : (Fin 3 × Fin 2 × Fin 2) ≃ Fin 12 :=
      { toFun := fun ⟨i, j, k⟩ => leafIdx i j k
        invFun := fun l => (leafBranch l, leafSub l, leafBit l)
        left_inv := fun ⟨i, j, k⟩ => by simp [leafBranch_idx, leafSub_idx, leafBit_idx]
        right_inv := fun l => leafIdx_inv l }
    rw [Finset.card_filter, ← Equiv.sum_comp eidx]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e12, eidx, Equiv.coe_fn_mk,
      leafBranch_idx, leafSub_idx, leafBit_idx]
  let branchFinset (i : Fin 3) : Finset (Fin 2 → Fin 2 → Bool) :=
    Finset.univ.filter (fun b =>
      (∀ j k, b j k = true → isoMask.testBit (leafIdx i j k).val = true) ∧
      ((if (!(La (leafIdx i 0 0) || b 0 0) && !(La (leafIdx i 0 1) || b 0 1)) then 1 else 0) +
       (if (!(La (leafIdx i 1 0) || b 1 0) && !(La (leafIdx i 1 1) || b 1 1)) then 1 else 0)) = (m i).val)
  have hpi :
      ∑ Li ∈ Finset.univ.filter (fun Li : Fin 12 → Bool =>
          (∀ l : Fin 12, Li l = true → isoMask.testBit l.val = true) ∧
          ∀ i : Fin 3, leafBranchM (fun l => La l || Li l) i = (m i).val),
        t ^ leafCard Li =
      ∑ f ∈ Fintype.piFinset branchFinset,
        ∏ i : Fin 3, t ^ (∑ j : Fin 2, ((if f i j 0 then 1 else 0) + (if f i j 1 then 1 else 0))) := by
    symm
    refine Finset.sum_nbij' (fun f => e12 f) (fun Li => e12.symm Li) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun l hl => ?_, fun i => ?_⟩
      · have hfl := (Finset.mem_filter.mp (hf (leafBranch l))).2.1 (leafSub l) (leafBit l) hl
        rwa [leafIdx_inv] at hfl
      · have hmi := (Finset.mem_filter.mp (hf i)).2.2
        simpa [leafBranchM, leafFreeW, e12, leafBranch_idx, leafSub_idx, leafBit_idx] using hmi
    · intro Li hLi
      rw [Finset.mem_filter] at hLi
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j k h => hLi.2.1 (leafIdx i j k) h, ?_⟩
      simpa [leafBranchM, leafFreeW, e12] using hLi.2.2 i
    · intro f _; exact e12.symm_apply_apply f
    · intro Li _; exact e12.apply_symm_apply Li
    · intro f _
      rw [Finset.prod_pow_eq_pow_sum, hcard_split f]
  have hprod_eq :
      ∑ Li ∈ Finset.univ.filter (fun Li : Fin 12 → Bool =>
          (∀ l : Fin 12, Li l = true → isoMask.testBit l.val = true) ∧
          ∀ i : Fin 3, leafBranchM (fun l => La l || Li l) i = (m i).val),
        t ^ leafCard Li =
      ∏ i : Fin 3, polyEvalInt (actBranchWeight
          (leafFreeW La i 0)
          ((if isoMask.testBit (leafIdx i 0 0).val then 1 else 0) + (if isoMask.testBit (leafIdx i 0 1).val then 1 else 0))
          (leafFreeW La i 1)
          ((if isoMask.testBit (leafIdx i 1 0).val then 1 else 0) + (if isoMask.testBit (leafIdx i 1 1).val then 1 else 0))
          (m i).val) t := by
    rw [hpi, sum_piFinset_prod (f := fun (_ : Fin 3) (b : Fin 2 → Fin 2 → Bool) =>
      t ^ (∑ j : Fin 2, ((if b j 0 then 1 else 0) + (if b j 1 then 1 else 0))))]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact iso_branch_sum Fmask Emask La hLmask isoMask hiso i (m i) t
  rw [hprod_eq]

/-- Exact DFS invariant: balanced-tree `activeDfs` sums `addActiveContribution` over every
independent subset of `verts` disjoint from `forb`. -/
private theorem rowEvalReal_activeDfs (Fmask Emask isoMask : ℕ)
    (hiso : ∀ l : Fin 12, isoMask.testBit l.val = (FOfMask Fmask l && decide (leafAdjMask Emask l.val = 0)))
    (verts : List (ℕ × ℕ))
    (hverts_lt : ∀ p ∈ verts, p.1 < 12 ∧ p.2 = leafAdjMask Emask p.1 ∧
      Fmask.testBit p.1 = true ∧ leafAdjMask Emask p.1 ≠ 0)
    (hverts_nd : (verts.map Prod.fst).Nodup)
    (Lmask cov c forb : ℕ)
    (hL_disj : ∀ p ∈ verts, Lmask.testBit p.1 = false)
    (hL_act : ∀ l : Fin 12, FOfMask Lmask l = true → FOfMask Fmask l = true ∧ leafAdjMask Emask l.val ≠ 0)
    (hcov : ∀ k : Fin 12, cov.testBit k.val = (coveredMask ((List.range 12).map (leafAdjMask Emask)) Lmask).testBit k.val)
    (hc : c = leafCard (FOfMask Lmask))
    (hforb : ∀ (p : ℕ × ℕ) (hp : p ∈ verts), forb.testBit p.1 =
      decide (∃ l : Fin 12, (FOfMask Lmask l && EOfMask Emask l ⟨p.1, (hverts_lt p hp).1⟩) = true))
    (t u : ℝ) (nu : Fin 15 → ℝ) :
    rowEvalReal (activeDfs Fmask
      (((isoMask >>> 0) &&& 1) + ((isoMask >>> 1) &&& 1))
      (((isoMask >>> 2) &&& 1) + ((isoMask >>> 3) &&& 1))
      (((isoMask >>> 4) &&& 1) + ((isoMask >>> 5) &&& 1))
      (((isoMask >>> 6) &&& 1) + ((isoMask >>> 7) &&& 1))
      (((isoMask >>> 8) &&& 1) + ((isoMask >>> 9) &&& 1))
      (((isoMask >>> 10) &&& 1) + ((isoMask >>> 11) &&& 1))
      verts Lmask cov c forb) t u nu =
      ∑ La ∈ Finset.univ.filter (fun La : Fin 12 → Bool =>
          (∀ l : Fin 12, La l = true → FOfMask Lmask l = true ∨ l.val ∈ verts.map Prod.fst) ∧
          (∀ l : Fin 12, FOfMask Lmask l = true → La l = true) ∧
          (∀ l1 l2 : Fin 12, La l1 = true → La l2 = true →
            (FOfMask Lmask l1 = false ∨ FOfMask Lmask l2 = false) → EOfMask Emask l1 l2 = false)),
        ∑ Li ∈ Finset.univ.filter (fun Li : Fin 12 → Bool =>
            ∀ l : Fin 12, Li l = true → isoMask.testBit l.val = true),
          let L : Fin 12 → Bool := fun l => La l || Li l
          t ^ (leafCard L) *
            let im := polyEvalInt (d3InteriorI (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t
            let iv := polyEvalInt (d3InteriorIv (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t
            (u * im - iv - (∑ j : Fin 15, nu j * leafEdgeDiff (FOfMask Fmask) (EOfMask Emask) L j) * im) := by
  induction verts generalizing Lmask cov c forb with
  | nil =>
    unfold activeDfs
    have hsing :
        Finset.univ.filter (fun La : Fin 12 → Bool =>
          (∀ l : Fin 12, La l = true → FOfMask Lmask l = true ∨ l.val ∈ ([] : List (ℕ × ℕ)).map Prod.fst) ∧
          (∀ l : Fin 12, FOfMask Lmask l = true → La l = true) ∧
          (∀ l1 l2 : Fin 12, La l1 = true → La l2 = true →
            (FOfMask Lmask l1 = false ∨ FOfMask Lmask l2 = false) → EOfMask Emask l1 l2 = false)) =
        {FOfMask Lmask} := by
      ext La
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        List.map_nil, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨h1, h2, _⟩
        funext l
        apply Bool.eq_iff_iff.mpr
        exact ⟨h1 l, h2 l⟩
      · rintro rfl
        exact ⟨fun _ h => h, fun _ h => h, fun _ _ h1 h2 h3 => by rcases h3 with h3 | h3 <;> simp_all⟩
    rw [rowEvalReal_addActiveContribution Fmask Emask isoMask Lmask cov c t u nu hiso hcov hc,
        ← sum_iso_eq_active_term Fmask Emask isoMask Lmask hL_act hiso t u nu,
        hsing, Finset.sum_singleton]
  | cons hd tl ih =>
    rcases hd with ⟨v, av⟩
    have hv_spec := hverts_lt (v, av) List.mem_cons_self
    have hv_lt : v < 12 := hv_spec.1
    have hav_eq : av = leafAdjMask Emask v := hv_spec.2.1
    let vFin : Fin 12 := ⟨v, hv_lt⟩
    have htl_lt : ∀ p ∈ tl, p.1 < 12 ∧ p.2 = leafAdjMask Emask p.1 ∧
        Fmask.testBit p.1 = true ∧ leafAdjMask Emask p.1 ≠ 0 :=
      fun p hp => hverts_lt p (List.mem_cons_of_mem _ hp)
    rw [List.map_cons, List.nodup_cons] at hverts_nd
    rcases hverts_nd with ⟨hv_not_tl, htl_nd⟩
    have hv_not_L : FOfMask Lmask vFin = false := by
      rw [FOfMask_eq_testBit]; exact hL_disj (v, av) List.mem_cons_self
    have htl_disj : ∀ p ∈ tl, Lmask.testBit p.1 = false :=
      fun p hp => hL_disj p (List.mem_cons_of_mem _ hp)
    have htl_forb : ∀ (p : ℕ × ℕ) (hp : p ∈ tl), forb.testBit p.1 =
        decide (∃ l : Fin 12, (FOfMask Lmask l && EOfMask Emask l ⟨p.1, (htl_lt p hp).1⟩) = true) :=
      fun p hp => hforb p (List.mem_cons_of_mem _ hp)
    unfold activeDfs
    let S_all := Finset.univ.filter (fun La : Fin 12 → Bool =>
      (∀ l : Fin 12, La l = true → FOfMask Lmask l = true ∨ l.val ∈ ((v, av) :: tl).map Prod.fst) ∧
      (∀ l : Fin 12, FOfMask Lmask l = true → La l = true) ∧
      (∀ l1 l2 : Fin 12, La l1 = true → La l2 = true →
        (FOfMask Lmask l1 = false ∨ FOfMask Lmask l2 = false) → EOfMask Emask l1 l2 = false))
    let S_no := Finset.univ.filter (fun La : Fin 12 → Bool =>
      (∀ l : Fin 12, La l = true → FOfMask Lmask l = true ∨ l.val ∈ tl.map Prod.fst) ∧
      (∀ l : Fin 12, FOfMask Lmask l = true → La l = true) ∧
      (∀ l1 l2 : Fin 12, La l1 = true → La l2 = true →
        (FOfMask Lmask l1 = false ∨ FOfMask Lmask l2 = false) → EOfMask Emask l1 l2 = false))
    have hS_no_eq : S_all.filter (fun La => La vFin = false) = S_no := by
      ext La
      simp only [S_all, S_no, Finset.mem_filter, Finset.mem_univ, true_and, List.map_cons, List.mem_cons]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, hv0⟩
        refine ⟨fun l hl => ?_, h2, h3⟩
        rcases h1 l hl with hL | heq | htl
        · exact Or.inl hL
        · exfalso
          have hlv : l = vFin := Fin.ext heq
          rw [hlv] at hl; simp [hv0] at hl
        · exact Or.inr htl
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨fun l hl => ?_, h2, h3⟩, ?_⟩
        · rcases h1 l hl with hL | htl
          · exact Or.inl hL
          · exact Or.inr (Or.inr htl)
        · cases hv : La vFin with
          | false => rfl
          | true =>
            exfalso
            rcases h1 vFin hv with hL | htl
            · simp [hv_not_L] at hL
            · exact hv_not_tl htl
    rw [and_one_beq_zero]
    have hforb_v := hforb (v, av) List.mem_cons_self
    cases hfv : forb.testBit v with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hno_yes : S_all = S_no := by
        rw [← hS_no_eq]
        ext La
        rw [Finset.mem_filter (s := S_all)]
        refine ⟨fun hmem => ⟨hmem, ?_⟩, fun h => h.1⟩
        cases hv : La vFin with
        | false => rfl
        | true =>
          exfalso
          rw [hfv] at hforb_v
          symm at hforb_v
          rw [decide_eq_true_eq] at hforb_v
          rcases hforb_v with ⟨l, hbl⟩
          rw [Bool.and_eq_true] at hbl
          rw [Finset.mem_filter] at hmem
          have hl_in := hmem.2.2.1 l hbl.1
          have hEfalse := hmem.2.2.2 l vFin hl_in hv (Or.inr hv_not_L)
          dsimp only [vFin] at hEfalse
          rw [hEfalse] at hbl
          exact Bool.false_ne_true hbl.2
      rw [ih htl_lt htl_nd Lmask cov c forb htl_disj hL_act hcov hc htl_forb]
      change ∑ La ∈ S_no, _ = ∑ La ∈ S_all, _
      rw [hno_yes]
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      let Lmask1 := Lmask ||| (1 <<< v)
      let forb1 := forb ||| av
      have hL1_bit : ∀ l : Fin 12, FOfMask Lmask1 l = (FOfMask Lmask l || decide (l = vFin)) := by
        intro l
        rw [FOfMask_eq_testBit, FOfMask_eq_testBit]
        dsimp [Lmask1]
        rw [Nat.testBit_or, testBit_one_shiftLeft_eq]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Fin.ext_iff, vFin, eq_comm]
      have htl_disj1 : ∀ p ∈ tl, Lmask1.testBit p.1 = false := by
        intro p hp
        have hp_lt := (htl_lt p hp).1
        have hp_ne : (⟨p.1, hp_lt⟩ : Fin 12) ≠ vFin := by
          intro heq
          exact hv_not_tl (List.mem_map.mpr ⟨p, hp, congrArg Fin.val heq⟩)
        have := hL1_bit ⟨p.1, hp_lt⟩
        rw [FOfMask_eq_testBit, FOfMask_eq_testBit] at this
        rw [this, htl_disj p hp]
        simp [hp_ne]
      have hL1_act : ∀ l : Fin 12, FOfMask Lmask1 l = true →
          FOfMask Fmask l = true ∧ leafAdjMask Emask l.val ≠ 0 := by
        intro l hl
        rw [hL1_bit, Bool.or_eq_true, decide_eq_true_eq] at hl
        rcases hl with hL | rfl
        · exact hL_act l hL
        · exact ⟨by rw [FOfMask_eq_testBit]; exact hv_spec.2.2.1, hv_spec.2.2.2⟩
      have hcov1 : ∀ k : Fin 12, (cov ||| av).testBit k.val =
          (coveredMask ((List.range 12).map (leafAdjMask Emask)) Lmask1).testBit k.val := by
        intro k
        rw [Nat.testBit_or, hcov k, coveredMask_testBit, coveredMask_testBit,
            hav_eq, leafAdjMask_testBit Emask vFin k]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, hL1_bit]
        constructor
        · rintro (⟨l, hE, hL⟩ | hEv)
          · exact ⟨l, hE, Or.inl hL⟩
          · exact ⟨vFin, by rwa [EOfMask_symm], Or.inr rfl⟩
        · rintro ⟨l, hE, hL | rfl⟩
          · exact Or.inl ⟨l, hE, hL⟩
          · exact Or.inr (by rwa [EOfMask_symm])
      have hc1 : c + 1 = leafCard (FOfMask Lmask1) := by
        rw [hc]
        unfold leafCard
        have hfil : Finset.univ.filter (fun l : Fin 12 => FOfMask Lmask1 l = true) =
            insert vFin (Finset.univ.filter (fun l : Fin 12 => FOfMask Lmask l = true)) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            hL1_bit, Bool.or_eq_true, decide_eq_true_eq, or_comm]
        have hnotmem : vFin ∉ Finset.univ.filter (fun l : Fin 12 => FOfMask Lmask l = true) := by
          simp [hv_not_L]
        rw [hfil, Finset.card_insert_of_notMem hnotmem]
      have htl_forb1 : ∀ (p : ℕ × ℕ) (hp : p ∈ tl), forb1.testBit p.1 =
          decide (∃ l : Fin 12, (FOfMask Lmask1 l && EOfMask Emask l ⟨p.1, (htl_lt p hp).1⟩) = true) := by
        intro p hp
        let pFin : Fin 12 := ⟨p.1, (htl_lt p hp).1⟩
        dsimp [forb1]
        rw [Nat.testBit_or, htl_forb p hp, hav_eq, leafAdjMask_testBit Emask vFin pFin]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, hL1_bit]
        constructor
        · rintro (⟨l, hL, hE⟩ | hEv)
          · exact ⟨l, Or.inl hL, hE⟩
          · exact ⟨vFin, Or.inr rfl, hEv⟩
        · rintro ⟨l, hL | rfl, hE⟩
          · exact Or.inl ⟨l, hL, hE⟩
          · exact Or.inr hE
      rw [rowEvalReal_add,
          ih htl_lt htl_nd Lmask cov c forb htl_disj hL_act hcov hc htl_forb,
          ih htl_lt htl_nd Lmask1 (cov ||| av) (c + 1) forb1 htl_disj1 hL1_act hcov1 hc1 htl_forb1]
      let S_yes := Finset.univ.filter (fun La : Fin 12 → Bool =>
        (∀ l : Fin 12, La l = true → FOfMask Lmask1 l = true ∨ l.val ∈ tl.map Prod.fst) ∧
        (∀ l : Fin 12, FOfMask Lmask1 l = true → La l = true) ∧
        (∀ l1 l2 : Fin 12, La l1 = true → La l2 = true →
          (FOfMask Lmask1 l1 = false ∨ FOfMask Lmask1 l2 = false) → EOfMask Emask l1 l2 = false))
      have hS_yes_eq : S_all.filter (fun La => La vFin = true) = S_yes := by
        ext La
        simp only [S_all, S_yes, Finset.mem_filter, Finset.mem_univ, true_and, List.map_cons, List.mem_cons]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, hv1⟩
          refine ⟨fun l hl => ?_, fun l hl => ?_, fun l1 l2 hl1 hl2 hor => ?_⟩
          · rcases h1 l hl with hL | heq | htl
            · left; rw [hL1_bit, hL]; rfl
            · left; rw [hL1_bit, show l = vFin from Fin.ext heq]; simp
            · right; exact htl
          · rw [hL1_bit, Bool.or_eq_true, decide_eq_true_eq] at hl
            rcases hl with hL | rfl
            · exact h2 l hL
            · exact hv1
          · apply h3 l1 l2 hl1 hl2
            rcases hor with h | h
            · left; rw [hL1_bit, Bool.or_eq_false_iff] at h; exact h.1
            · right; rw [hL1_bit, Bool.or_eq_false_iff] at h; exact h.1
        · rintro ⟨h1, h2, h3⟩
          have hv1 : La vFin = true := h2 vFin (by rw [hL1_bit]; simp)
          refine ⟨⟨fun l hl => ?_, fun l hl => h2 l (by rw [hL1_bit, hl]; rfl), fun l1 l2 hl1 hl2 hor => ?_⟩, hv1⟩
          · rcases h1 l hl with hL1 | htl
            · rw [hL1_bit, Bool.or_eq_true, decide_eq_true_eq] at hL1
              rcases hL1 with hL | rfl
              · exact Or.inl hL
              · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr htl)
          · by_cases h1v : l1 = vFin
            · subst h1v
              by_cases h2L : FOfMask Lmask l2 = true
              · rw [hfv] at hforb_v
                symm at hforb_v
                rw [decide_eq_false_iff_not, not_exists] at hforb_v
                have h2v_bad := hforb_v l2
                rw [Bool.and_eq_true, not_and] at h2v_bad
                rw [EOfMask_symm]
                exact Bool.eq_false_iff.mpr (h2v_bad h2L)
              · have h2f : FOfMask Lmask l2 = false := Bool.eq_false_iff.mpr h2L
                by_cases h2v : l2 = vFin
                · subst h2v; exact EOfMask_irrefl Emask vFin
                · exact h3 vFin l2 hl1 hl2 (Or.inr (by rw [hL1_bit, h2f]; simp [h2v]))
            · by_cases h2v : l2 = vFin
              · subst h2v
                by_cases h1L : FOfMask Lmask l1 = true
                · rw [hfv] at hforb_v
                  symm at hforb_v
                  rw [decide_eq_false_iff_not, not_exists] at hforb_v
                  have h1v_bad := hforb_v l1
                  rw [Bool.and_eq_true, not_and] at h1v_bad
                  exact Bool.eq_false_iff.mpr (h1v_bad h1L)
                · have h1f : FOfMask Lmask l1 = false := Bool.eq_false_iff.mpr h1L
                  exact h3 l1 vFin hl1 hl2 (Or.inl (by rw [hL1_bit, h1f]; simp [h1v]))
              · apply h3 l1 l2 hl1 hl2
                rcases hor with h | h
                · left; rw [hL1_bit, h]; simp [h1v]
                · right; rw [hL1_bit, h]; simp [h2v]
      have hsplit := Finset.sum_filter_add_sum_filter_not S_all (fun La => La vFin = false)
        (fun La => ∑ Li ∈ Finset.univ.filter (fun Li : Fin 12 → Bool =>
            ∀ l : Fin 12, Li l = true → isoMask.testBit l.val = true),
          let L : Fin 12 → Bool := fun l => La l || Li l
          t ^ (leafCard L) *
            let im := polyEvalInt (d3InteriorI (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t
            let iv := polyEvalInt (d3InteriorIv (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t
            (u * im - iv - (∑ j : Fin 15, nu j * leafEdgeDiff (FOfMask Fmask) (EOfMask Emask) L j) * im))
      have hnot_eq : S_all.filter (fun La => ¬ La vFin = false) = S_all.filter (fun La => La vFin = true) := by
        ext La; simp only [Finset.mem_filter, Bool.not_eq_false]
      rw [hnot_eq, hS_no_eq, hS_yes_eq] at hsplit
      exact hsplit

/-- Main soundness theorem: for EVERY `(Fmask, Emask)` (`Fmask < 4096`), `evalActiveRow Fmask Emask`
computes the exact 17 polynomials of `configSlackReal (FOfMask Fmask) (EOfMask Emask)`. -/
theorem evalActiveRow_eq_configSlackReal (Fmask Emask : ℕ) (t u : ℝ) (nu : Fin 15 → ℝ) :
    rowEvalReal (evalActiveRow Fmask Emask) t u nu =
      configSlackReal (FOfMask Fmask) (EOfMask Emask) t u nu := by
  unfold evalActiveRow
  simp only [forceNat012_eq]
  set isoMask : ℕ :=
    (List.range 12).foldl (fun acc l =>
      if (((Fmask >>> l) &&& 1) == 1) && (leafAdjMask Emask l == 0) then
        acc ||| (1 <<< l)
      else acc) 0
  set actVerts : List (ℕ × ℕ) :=
    (List.range 12).filterMap fun l =>
      let av := leafAdjMask Emask l
      if (((Fmask >>> l) &&& 1) == 1) && (av != 0) then some (l, av) else none
  have hiso : ∀ l : Fin 12, isoMask.testBit l.val = (FOfMask Fmask l && decide (leafAdjMask Emask l.val = 0)) := by
    have hfold : ∀ (ls : List ℕ) (acc k : ℕ),
        (ls.foldl (fun a l =>
          if (((Fmask >>> l) &&& 1) == 1) && (leafAdjMask Emask l == 0) then a ||| (1 <<< l) else a) acc).testBit k =
        (acc.testBit k || ls.any fun l => (((Fmask >>> l) &&& 1) == 1) && (leafAdjMask Emask l == 0) && decide (l = k)) := by
      intro ls
      induction ls with
      | nil => intro acc k; simp
      | cons hd tl ih =>
        intro acc k
        rw [List.foldl_cons, ih, List.any_cons]
        cases hc : (((Fmask >>> hd) &&& 1) == 1) && (leafAdjMask Emask hd == 0)
        · simp
        · simp only [Bool.true_and, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft_eq, Bool.or_assoc]
    intro l
    dsimp [isoMask]
    rw [hfold, Nat.zero_testBit, Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, and_one_beq_one, beq_iff_eq,
      decide_eq_true_eq, FOfMask_eq_testBit]
    constructor
    · rintro ⟨m, _, ⟨hF, hA⟩, rfl⟩; exact ⟨hF, hA⟩
    · rintro ⟨hF, hA⟩; exact ⟨l.val, l.isLt, ⟨hF, hA⟩, rfl⟩
  have hmem_act : ∀ l av, (l, av) ∈ actVerts ↔
      l < 12 ∧ av = leafAdjMask Emask l ∧ Fmask.testBit l = true ∧ leafAdjMask Emask l ≠ 0 := by
    intro l av
    dsimp [actVerts]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨m, hm, hsome⟩
      rw [List.mem_range] at hm
      split_ifs at hsome with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, and_one_beq_one, bne_iff_ne] at hc
      exact ⟨hm, rfl, hc.1, hc.2⟩
    · rintro ⟨hlt, rfl, hF, hne⟩
      refine ⟨l, List.mem_range.mpr hlt, ?_⟩
      have hbne : (leafAdjMask Emask l != 0) = true := bne_iff_ne.mpr hne
      simp only [and_one_beq_one, hF, hbne, Bool.and_true, ↓reduceIte]
  have hmem_act_fst : ∀ l : Fin 12, l.val ∈ actVerts.map Prod.fst ↔
      FOfMask Fmask l = true ∧ leafAdjMask Emask l.val ≠ 0 := by
    intro l
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨a, av⟩, hav, rfl⟩
      have h := (hmem_act l.val av).mp hav
      rw [FOfMask_eq_testBit]
      exact ⟨h.2.2.1, h.2.2.2⟩
    · rintro ⟨hF, hne⟩
      rw [FOfMask_eq_testBit] at hF
      exact ⟨(l.val, leafAdjMask Emask l.val), (hmem_act l.val _).mpr ⟨l.isLt, rfl, hF, hne⟩, rfl⟩
  have hverts_lt : ∀ p ∈ actVerts, p.1 < 12 ∧ p.2 = leafAdjMask Emask p.1 ∧
      Fmask.testBit p.1 = true ∧ leafAdjMask Emask p.1 ≠ 0 := by
    rintro ⟨l, av⟩ hp; exact (hmem_act l av).mp hp
  have hverts_nd : (actVerts.map Prod.fst).Nodup := by
    have hsub : List.Sublist (actVerts.map Prod.fst) (List.range 12) := by
      dsimp [actVerts]
      have hgen : ∀ ls : List ℕ,
          List.Sublist ((ls.filterMap fun l =>
            let av := leafAdjMask Emask l
            if (((Fmask >>> l) &&& 1) == 1) && (av != 0) then some (l, av) else none).map Prod.fst) ls := by
        intro ls
        induction ls with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.filterMap_cons]
          split_ifs
          · simp only [List.map_cons]; exact List.Sublist.cons_cons hd ih
          · exact List.Sublist.cons hd ih
      exact hgen (List.range 12)
    exact (List.nodup_range (n := 12)).sublist hsub
  have hL0_false : ∀ l : Fin 12, FOfMask 0 l = false := by
    intro l; rw [FOfMask_eq_testBit, Nat.zero_testBit]
  have hcov0 : ∀ k : Fin 12, (0 : ℕ).testBit k.val =
      (coveredMask ((List.range 12).map (leafAdjMask Emask)) 0).testBit k.val := by
    intro k
    rw [Nat.zero_testBit, coveredMask_testBit]
    simp [hL0_false]
  have hc0 : 0 = leafCard (FOfMask 0) := by
    unfold leafCard
    simp [hL0_false]
  rw [rowEvalReal_activeDfs Fmask Emask isoMask hiso actVerts hverts_lt hverts_nd 0 0 0 0
      (fun _ _ => Nat.zero_testBit _)
      (fun l hl => by simp [hL0_false] at hl)
      hcov0 hc0
      (fun p hp => by simp [Nat.zero_testBit, hL0_false]) t u nu]
  -- Biject `(La, Li)` with `L ∈ Finset.univ.filter (isValidLeafSet (FOfMask Fmask) (EOfMask Emask))`!
  unfold configSlackReal
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun p : (Fin 12 → Bool) × (Fin 12 → Bool) => fun l => p.1 l || p.2 l)
    (fun L : Fin 12 → Bool =>
      (fun l => L l && decide (leafAdjMask Emask l.val ≠ 0),
       fun l => L l && decide (leafAdjMask Emask l.val = 0))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨La, Li⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨⟨hLa1, _, hLa3⟩, hLi⟩
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [Bool.or_eq_true] at hl
      rcases hl with ha | hi
      · rcases hLa1 l ha with h0 | hmem
        · simp [hL0_false] at h0
        · exact ((hmem_act_fst l).mp hmem).1
      · have := hLi l hi
        rw [hiso, Bool.and_eq_true] at this
        exact this.1
    · intro l1 l2 h1 h2
      rw [Bool.or_eq_true] at h1 h2
      rcases h1 with ha1 | hi1
      · rcases h2 with ha2 | hi2
        · exact hLa3 l1 l2 ha1 ha2 (Or.inl (hL0_false l1))
        · have := hLi l2 hi2
          rw [hiso, Bool.and_eq_true, decide_eq_true_eq] at this
          rw [EOfMask_symm]
          exact (leafAdjMask_eq_zero_iff Emask l2).mp this.2 l1
      · have := hLi l1 hi1
        rw [hiso, Bool.and_eq_true, decide_eq_true_eq] at this
        exact (leafAdjMask_eq_zero_iff Emask l1).mp this.2 l2
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    rcases hL with ⟨hLF, hLE⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, fun l hl => by simp [hL0_false] at hl, ?_⟩, ?_⟩
    · intro l hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      exact Or.inr ((hmem_act_fst l).mpr ⟨hLF l hl.1, hl.2⟩)
    · intro l1 l2 h1 h2 _
      simp only [Bool.and_eq_true] at h1 h2
      exact hLE l1 l2 h1.1 h2.1
    · intro l hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      rw [hiso, hLF l hl.1, hl.2]; simp
  · rintro ⟨La, Li⟩ hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    rcases hp with ⟨⟨_, hLa1, _, _⟩, ⟨_, hLi⟩⟩
    apply Prod.ext <;> (funext l; dsimp only)
    · by_cases hne : leafAdjMask Emask l.val ≠ 0
      · rw [decide_eq_true hne, Bool.and_true]
        cases hLi_l : Li l with
        | false => simp
        | true =>
          exfalso
          have := hLi l hLi_l
          rw [hiso, Bool.and_eq_true, decide_eq_true_eq] at this
          exact hne this.2
      · rw [decide_eq_false hne, Bool.and_false]
        cases hLa_l : La l with
        | false => rfl
        | true =>
          exfalso
          rcases hLa1 l hLa_l with h0 | hmem
          · simp [hL0_false] at h0
          · exact hne ((hmem_act_fst l).mp hmem).2
    · by_cases heq : leafAdjMask Emask l.val = 0
      · rw [decide_eq_true heq, Bool.and_true]
        cases hLa_l : La l with
        | false => simp
        | true =>
          exfalso
          rcases hLa1 l hLa_l with h0 | hmem
          · simp [hL0_false] at h0
          · exact ((hmem_act_fst l).mp hmem).2 heq
      · rw [decide_eq_false heq, Bool.and_false]
        cases hLi_l : Li l with
        | false => rfl
        | true =>
          exfalso
          have := hLi l hLi_l
          rw [hiso, Bool.and_eq_true, decide_eq_true_eq] at this
          exact heq this.2
  · intro L _
    funext l
    by_cases heq : leafAdjMask Emask l.val = 0 <;> simp [heq]
  · intro _ _; rfl

end CubicGirth
