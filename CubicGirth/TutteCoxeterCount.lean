module

public import CubicGirth.Basic
public import CubicGirth.Witness

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Pure-kernel proof that `i(Tutte–Coxeter) = 476187` via the 10-vertex independent cut `3*k`

Removing the independent set `S = {0, 3, 6, 9, 12, 15, 18, 21, 24, 27}` leaves five
pairwise non-adjacent 4-vertex paths `P_4`:
- `P_0 : 2 - 1 - 22 - 23`
- `P_1 : 5 - 4 - 13 - 14`
- `P_2 : 8 - 7 - 28 - 29`
- `P_3 : 11 - 10 - 19 - 20`
- `P_4 : 17 - 16 - 25 - 26`

For each of the `2^10 = 1024` subsets of `S`, exclude its neighbors on each path and
multiply the independent-set counts of the five remaining induced subgraphs. Summing
these products certifies `independentSetCount CubicGirthWitness.graph = 476187` in
pure kernel arithmetic.
-/

/-- The 10 cut vertices `3 * k` (`k : Fin 10`). -/
def cutVert (k : Fin 10) : Fin 30 := ⟨3 * k.val, by omega⟩

/-- The 20 remaining vertices arranged as 5 paths of 4 vertices `(a, b, c, d)` with edges
`a-b`, `b-c`, `c-d`. -/
def pathVert : Fin 5 → Fin 4 → Fin 30
  | ⟨0, _⟩, ⟨0, _⟩ => 2  | ⟨0, _⟩, ⟨1, _⟩ => 1  | ⟨0, _⟩, ⟨2, _⟩ => 22 | ⟨0, _⟩, ⟨_, _⟩ => 23
  | ⟨1, _⟩, ⟨0, _⟩ => 5  | ⟨1, _⟩, ⟨1, _⟩ => 4  | ⟨1, _⟩, ⟨2, _⟩ => 13 | ⟨1, _⟩, ⟨_, _⟩ => 14
  | ⟨2, _⟩, ⟨0, _⟩ => 8  | ⟨2, _⟩, ⟨1, _⟩ => 7  | ⟨2, _⟩, ⟨2, _⟩ => 28 | ⟨2, _⟩, ⟨_, _⟩ => 29
  | ⟨3, _⟩, ⟨0, _⟩ => 11 | ⟨3, _⟩, ⟨1, _⟩ => 10 | ⟨3, _⟩, ⟨2, _⟩ => 19 | ⟨3, _⟩, ⟨_, _⟩ => 20
  | ⟨_, _⟩, ⟨0, _⟩ => 17 | ⟨_, _⟩, ⟨1, _⟩ => 16 | ⟨_, _⟩, ⟨2, _⟩ => 25 | ⟨_, _⟩, ⟨_, _⟩ => 26

/-- Count of independent subsets of a `P_4` path `0 - 1 - 2 - 3` constrained by availability
booleans `(f0, f1, f2, f3)`. -/
def p4Count (f0 f1 f2 f3 : Bool) : Nat :=
  let n0 := 1 + if f0 then 1 else 0
  let t0 := if f1 then 1 else 0
  let n1 := n0 + t0
  let t1 := if f2 then n0 else 0
  let n2 := n1 + t1
  let t2 := if f3 then n1 else 0
  n2 + t2

/-- Bitmask of `S`-neighbors (in `0..9`, representing `3*k`) of `pathVert r p`. -/
def pathCutMask : Fin 5 → Fin 4 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => (1 <<< 1) ||| (1 <<< 3)
  | ⟨0, _⟩, ⟨1, _⟩ => 1 <<< 0
  | ⟨0, _⟩, ⟨2, _⟩ => 1 <<< 7
  | ⟨0, _⟩, ⟨_, _⟩ => (1 <<< 2) ||| (1 <<< 8)
  | ⟨1, _⟩, ⟨0, _⟩ => (1 <<< 2) ||| (1 <<< 6)
  | ⟨1, _⟩, ⟨1, _⟩ => 1 <<< 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1 <<< 4
  | ⟨1, _⟩, ⟨_, _⟩ => (1 <<< 5) ||| (1 <<< 7)
  | ⟨2, _⟩, ⟨0, _⟩ => (1 <<< 3) ||| (1 <<< 5)
  | ⟨2, _⟩, ⟨1, _⟩ => 1 <<< 2
  | ⟨2, _⟩, ⟨2, _⟩ => 1 <<< 9
  | ⟨2, _⟩, ⟨_, _⟩ => (1 <<< 0) ||| (1 <<< 4)
  | ⟨3, _⟩, ⟨0, _⟩ => (1 <<< 4) ||| (1 <<< 8)
  | ⟨3, _⟩, ⟨1, _⟩ => 1 <<< 3
  | ⟨3, _⟩, ⟨2, _⟩ => 1 <<< 6
  | ⟨3, _⟩, ⟨_, _⟩ => (1 <<< 7) ||| (1 <<< 9)
  | ⟨_, _⟩, ⟨0, _⟩ => (1 <<< 0) ||| (1 <<< 6)
  | ⟨_, _⟩, ⟨1, _⟩ => 1 <<< 5
  | ⟨_, _⟩, ⟨2, _⟩ => 1 <<< 8
  | ⟨_, _⟩, ⟨_, _⟩ => (1 <<< 1) ||| (1 <<< 9)

/-- Product of the five `P_4` counts after excluding neighbors of the subset of `S`
selected by the 10-bit `mask`. -/
def prodP4 (mask : Nat) : Nat :=
  let one (r : Fin 5) : Nat :=
    p4Count ((mask &&& pathCutMask r 0) == 0)
            ((mask &&& pathCutMask r 1) == 0)
            ((mask &&& pathCutMask r 2) == 0)
            ((mask &&& pathCutMask r 3) == 0)
  one 0 * one 1 * one 2 * one 3 * one 4

/-- At depth `d`, sum `prodP4 (mask ||| a)` over all natural numbers `a < 2^d`. At depth ten,
starting from zero, this visits each subset of the ten cut vertices once. -/
def sumProdP4Tree : Nat → Nat → Nat
  | 0, mask => prodP4 mask
  | d + 1, mask => sumProdP4Tree d mask + sumProdP4Tree d (mask ||| (1 <<< d))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem sumProdP4Tree_val : sumProdP4Tree 10 0 = 476187 := by
  decide

/-! ### Structural verification of the cut & path decomposition -/

theorem cutVert_indep :
    ∀ a b : Fin 10, ¬ CubicGirthWitness.graph.Adj (cutVert a) (cutVert b) := by
  decide

theorem pathVert_adj_iff :
    ∀ (r1 r2 : Fin 5) (p1 p2 : Fin 4),
      CubicGirthWitness.graph.Adj (pathVert r1 p1) (pathVert r2 p2) ↔
        r1 = r2 ∧ ((p1.val + 1 = p2.val) ∨ (p2.val + 1 = p1.val)) := by
  decide

theorem pathCutMask_spec :
    ∀ (r : Fin 5) (p : Fin 4) (k : Fin 10),
      CubicGirthWitness.graph.Adj (pathVert r p) (cutVert k) ↔
        (pathCutMask r p &&& (1 <<< k.val)) ≠ 0 := by
  decide

/-- Every vertex of `Fin 30` is uniquely either `cutVert k` or `pathVert r p`. -/
def vertEquiv : Fin 30 ≃ Fin 10 ⊕ (Fin 5 × Fin 4) :=
  { toFun := fun v =>
      match v.val with
      | 0  => Sum.inl 0 | 3  => Sum.inl 1 | 6  => Sum.inl 2 | 9  => Sum.inl 3
      | 12 => Sum.inl 4 | 15 => Sum.inl 5 | 18 => Sum.inl 6 | 21 => Sum.inl 7
      | 24 => Sum.inl 8 | 27 => Sum.inl 9
      | 2  => Sum.inr (0, 0) | 1  => Sum.inr (0, 1) | 22 => Sum.inr (0, 2) | 23 => Sum.inr (0, 3)
      | 5  => Sum.inr (1, 0) | 4  => Sum.inr (1, 1) | 13 => Sum.inr (1, 2) | 14 => Sum.inr (1, 3)
      | 8  => Sum.inr (2, 0) | 7  => Sum.inr (2, 1) | 28 => Sum.inr (2, 2) | 29 => Sum.inr (2, 3)
      | 11 => Sum.inr (3, 0) | 10 => Sum.inr (3, 1) | 19 => Sum.inr (3, 2) | 20 => Sum.inr (3, 3)
      | 17 => Sum.inr (4, 0) | 16 => Sum.inr (4, 1) | 25 => Sum.inr (4, 2) | _  => Sum.inr (4, 3)
    invFun := fun
      | Sum.inl k => cutVert k
      | Sum.inr (r, p) => pathVert r p
    left_inv := by decide
    right_inv := by decide }

/-- Availability of vertex `p` on a `P_4` path. -/
def p4Avail (f0 f1 f2 f3 : Bool) (p : Fin 4) : Bool :=
  match p.val with
  | 0 => f0
  | 1 => f1
  | 2 => f2
  | _ => f3

/-- `p4Count` counts the exact number of valid independent subsets of `Fin 4` along the path. -/
private theorem p4Count_eq_card (f0 f1 f2 f3 : Bool) :
    p4Count f0 f1 f2 f3 =
      ((Finset.univ : Finset (Fin 4)).powerset.filter fun s =>
        (∀ p ∈ s, p4Avail f0 f1 f2 f3 p = true) ∧
        (∀ p1 ∈ s, ∀ p2 ∈ s, ¬ (p1.val + 1 = p2.val ∨ p2.val + 1 = p1.val))).card := by
  let enc (s : Finset (Fin 4)) : Bool × Bool × Bool × Bool :=
    (decide ((0 : Fin 4) ∈ s), decide ((1 : Fin 4) ∈ s),
     decide ((2 : Fin 4) ∈ s), decide ((3 : Fin 4) ∈ s))
  let dec : Bool × Bool × Bool × Bool → Finset (Fin 4)
    | (b0, b1, b2, b3) =>
      (if b0 then {(0 : Fin 4)} else ∅) ∪ (if b1 then {1} else ∅) ∪
      (if b2 then {2} else ∅) ∪ (if b3 then {3} else ∅)
  let okB : Bool × Bool × Bool × Bool → Bool
    | (b0, b1, b2, b3) =>
      (!b0 || f0) && (!b1 || f1) && (!b2 || f2) && (!b3 || f3) &&
      !(b0 && b1) && !(b1 && b2) && !(b2 && b3)
  have hcard :
      ((Finset.univ : Finset (Fin 4)).powerset.filter fun s =>
        (∀ p ∈ s, p4Avail f0 f1 f2 f3 p = true) ∧
        (∀ p1 ∈ s, ∀ p2 ∈ s, ¬ (p1.val + 1 = p2.val ∨ p2.val + 1 = p1.val))).card =
      (Finset.univ.filter fun b : Bool × Bool × Bool × Bool => okB b = true).card := by
    refine Finset.card_bij (fun s _ => enc s) ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_powerset, subset_univ, true_and] at hs
      simp only [mem_filter, mem_univ, true_and, enc, okB]
      have h0 : (0 : Fin 4) ∈ s → f0 = true := hs.1 0
      have h1 : (1 : Fin 4) ∈ s → f1 = true := hs.1 1
      have h2 : (2 : Fin 4) ∈ s → f2 = true := hs.1 2
      have h3 : (3 : Fin 4) ∈ s → f3 = true := hs.1 3
      have e01 : (0 : Fin 4) ∈ s → (1 : Fin 4) ∈ s → False :=
        fun m0 m1 => hs.2 0 m0 1 m1 (Or.inl rfl)
      have e12 : (1 : Fin 4) ∈ s → (2 : Fin 4) ∈ s → False :=
        fun m1 m2 => hs.2 1 m1 2 m2 (Or.inl rfl)
      have e23 : (2 : Fin 4) ∈ s → (3 : Fin 4) ∈ s → False :=
        fun m2 m3 => hs.2 2 m2 3 m3 (Or.inl rfl)
      by_cases m0 : (0 : Fin 4) ∈ s <;> by_cases m1 : (1 : Fin 4) ∈ s <;>
        by_cases m2 : (2 : Fin 4) ∈ s <;> by_cases m3 : (3 : Fin 4) ∈ s <;>
        simp_all
    · intro s1 _ s2 _ h
      simp only [enc, Prod.mk.injEq, decide_eq_decide] at h
      ext p; fin_cases p <;> simp [h]
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      rcases b with ⟨b0, b1, b2, b3⟩
      refine ⟨dec (b0, b1, b2, b3), ?_, ?_⟩
      · simp only [mem_filter, mem_powerset, subset_univ, true_and, dec]
        simp only [okB] at hb
        constructor
        · intro p hp; fin_cases p <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
            simp_all [p4Avail]
        · intro p1 hp1 p2 hp2; fin_cases p1 <;> fin_cases p2 <;>
            cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all
      · simp only [enc, dec]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  rw [hcard]
  cases f0 <;> cases f1 <;> cases f2 <;> cases f3 <;> decide

/-- Bitmask of a subset `A ⊆ Fin 10` via bitwise OR fold. -/
def maskOfCut (A : Finset (Fin 10)) : Nat :=
  A.fold (· ||| ·) 0 (fun k => 1 <<< k.val)

private theorem testBit_one_shl (a b : Nat) :
    (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = b
  · subst h; simp
  · by_cases hle : a ≤ b
    · cases hba : b - a with
      | zero => omega
      | succ k => simp [hle, h, Nat.testBit_succ]
    · simp [hle, h]

private theorem testBit_maskOfCut (A : Finset (Fin 10)) (k : Fin 10) :
    (maskOfCut A).testBit k.val = decide (k ∈ A) := by
  induction A using Finset.induction_on with
  | empty => simp [maskOfCut]
  | @insert a s ha ih =>
    unfold maskOfCut at ih ⊢
    rw [Finset.fold_insert ha, Nat.testBit_or, ih, testBit_one_shl]
    by_cases hka : k = a
    · subst hka; simp
    · have hne : a.val ≠ k.val := fun h => hka (Fin.ext h.symm)
      simp [hne, hka]

private theorem testBit_maskOfCut_of_ge (A : Finset (Fin 10)) {b : Nat} (hb : 10 ≤ b) :
    (maskOfCut A).testBit b = false := by
  induction A using Finset.induction_on with
  | empty => simp [maskOfCut]
  | @insert a s ha ih =>
    unfold maskOfCut at ih ⊢
    rw [Finset.fold_insert ha, Nat.testBit_or, ih, testBit_one_shl]
    have hne : a.val ≠ b := by omega
    simp [hne]

private theorem maskOfCut_insert (A : Finset (Fin 10)) (a : Fin 10) (ha : a ∉ A) :
    maskOfCut (insert a A) = maskOfCut A ||| (1 <<< a.val) := by
  unfold maskOfCut
  rw [Finset.fold_insert ha, Nat.or_comm]

private theorem and_maskOfCut_eq_zero_iff (A : Finset (Fin 10)) (r : Fin 5) (p : Fin 4) :
    (maskOfCut A &&& pathCutMask r p) = 0 ↔
      ∀ k ∈ A, ¬ CubicGirthWitness.graph.Adj (pathVert r p) (cutVert k) := by
  constructor
  · intro h k hk hadj
    have hbit := (pathCutMask_spec r p k).mp hadj
    have htb : (pathCutMask r p).testBit k.val = true := by
      by_contra hf
      have hf' : (pathCutMask r p).testBit k.val = false := Bool.eq_false_iff.mpr hf
      apply hbit
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.testBit_and, testBit_one_shl, Nat.zero_testBit]
      by_cases hbk : k.val = b
      · subst hbk; simp [hf']
      · simp [hbk]
    have h0 := congrArg (fun x => x.testBit k.val) h
    simp [Nat.testBit_and, testBit_maskOfCut A k, hk, htb] at h0
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_cases hb : b < 10
    · let k : Fin 10 := ⟨b, hb⟩
      by_cases hk : k ∈ A
      · right
        have hnot := hall k hk
        have hzero : (pathCutMask r p &&& (1 <<< k.val)) = 0 := by
          by_contra hne
          exact hnot ((pathCutMask_spec r p k).mpr hne)
        have htb := congrArg (fun x => x.testBit b) hzero
        simpa [k, Nat.testBit_and, testBit_one_shl] using htb
      · left
        simpa [k, hk] using testBit_maskOfCut A k
    · left
      exact testBit_maskOfCut_of_ge A (by omega)

private theorem sumProdP4Tree_eq_sum (d : Nat) (hd : d ≤ 10) :
    ∀ (B : Finset (Fin 10)),
      (∀ k ∈ B, d ≤ k.val) →
      sumProdP4Tree d (maskOfCut B) =
        ∑ A ∈ (Finset.univ.filter (fun k : Fin 10 => k.val < d)).powerset,
          prodP4 (maskOfCut (A ∪ B)) := by
  induction d with
  | zero =>
    intro B _
    have hfilt : Finset.univ.filter (fun k : Fin 10 => k.val < 0) = ∅ := by ext k; simp
    rw [hfilt, Finset.powerset_empty, Finset.sum_singleton]
    simp [sumProdP4Tree]
  | succ m ih =>
    intro B hB
    have hm10 : m ≤ 10 := Nat.le_of_succ_le hd
    let km : Fin 10 := ⟨m, hd⟩
    have hkm_notin_B : km ∉ B := fun h => by have := hB km h; simp [km] at this
    have hB' : ∀ k ∈ B, m ≤ k.val := fun k hk => Nat.le_of_succ_le (hB k hk)
    have hB_ins : ∀ k ∈ insert km B, m ≤ k.val := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkB
      · exact le_rfl
      · exact hB' k hkB
    have hsplit : Finset.univ.filter (fun k : Fin 10 => k.val < m + 1) =
        insert km (Finset.univ.filter (fun k : Fin 10 => k.val < m)) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, km]; omega
    have hkm_notin_low : km ∉ Finset.univ.filter (fun k : Fin 10 => k.val < m) := by simp [km]
    rw [sumProdP4Tree, ih hm10 B hB', ← maskOfCut_insert B km hkm_notin_B,
      ih hm10 (insert km B) hB_ins, hsplit, Finset.powerset_insert, Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun A _ => ?_
        congr 2
        ext x; simp [Finset.mem_union, Finset.mem_insert]
      · intro A1 hA1 A2 hA2 heq
        have h1 : km ∉ A1 := fun h => hkm_notin_low (Finset.mem_powerset.mp hA1 h)
        have h2 : km ∉ A2 := fun h => hkm_notin_low (Finset.mem_powerset.mp hA2 h)
        have := congrArg (fun s => s.erase km) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rcases Finset.mem_image.mp hA2 with ⟨C, _, rfl⟩
      exact hkm_notin_low (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self km C))

private theorem vertEquiv_cut (k : Fin 10) : vertEquiv (cutVert k) = Sum.inl k := by
  fin_cases k <;> rfl

private theorem vertEquiv_path (r : Fin 5) (p : Fin 4) :
    vertEquiv (pathVert r p) = Sum.inr (r, p) := by
  fin_cases r <;> fin_cases p <;> rfl

private theorem vertEquiv_inv_inl {v : Fin 30} {k : Fin 10} (h : vertEquiv v = Sum.inl k) :
    cutVert k = v := by
  have hv : vertEquiv.invFun (vertEquiv v) = v := vertEquiv.left_inv v
  rw [h] at hv
  exact hv

private theorem vertEquiv_inv_inr {v : Fin 30} {r : Fin 5} {p : Fin 4}
    (h : vertEquiv v = Sum.inr (r, p)) : pathVert r p = v := by
  have hv : vertEquiv.invFun (vertEquiv v) = v := vertEquiv.left_inv v
  rw [h] at hv
  exact hv

private theorem independentSetCount_of_decomp (G : SimpleGraph (Fin 30)) [DecidableRel G.Adj]
    (U30 : Finset (Fin 30)) (hU30 : U30 = Finset.univ)
    (U10 : Finset (Fin 10)) (hU10 : U10 = Finset.univ)
    (hcut_indep : ∀ a b : Fin 10, ¬ G.Adj (cutVert a) (cutVert b))
    (hpath_adj : ∀ (r1 r2 : Fin 5) (p1 p2 : Fin 4),
      G.Adj (pathVert r1 p1) (pathVert r2 p2) ↔
        r1 = r2 ∧ ((p1.val + 1 = p2.val) ∨ (p2.val + 1 = p1.val)))
    (hcut_mask : ∀ (r : Fin 5) (p : Fin 4) (k : Fin 10),
      G.Adj (pathVert r p) (cutVert k) ↔ (pathCutMask r p &&& (1 <<< k.val)) ≠ 0) :
    (U30.powerset.filter fun s : Finset (Fin 30) => G.IsIndepSet (s : Set (Fin 30))).card = 476187 := by
  have hand : ∀ (A : Finset (Fin 10)) (r : Fin 5) (p : Fin 4),
      (maskOfCut A &&& pathCutMask r p) = 0 ↔
        ∀ k ∈ A, ¬ G.Adj (pathVert r p) (cutVert k) := by
    intro A r p
    rw [and_maskOfCut_eq_zero_iff]
    refine forall₂_congr fun k _ => ?_
    rw [pathCutMask_spec, ← hcut_mask]
  rw [← sumProdP4Tree_val]
  have hempty : (0 : Nat) = maskOfCut ∅ := rfl
  rw [hempty, sumProdP4Tree_eq_sum 10 le_rfl ∅ (by simp)]
  have huniv : Finset.univ.filter (fun k : Fin 10 => k.val < 10) = U10 := by
    rw [hU10]; ext k; simp
  rw [huniv]
  simp only [Finset.union_empty]
  let pathValid (A : Finset (Fin 10)) (r : Fin 5) : Finset (Finset (Fin 4)) :=
    (Finset.univ : Finset (Fin 4)).powerset.filter fun s =>
      (∀ p ∈ s, ∀ k ∈ A, ¬ G.Adj (pathVert r p) (cutVert k)) ∧
      (∀ p1 ∈ s, ∀ p2 ∈ s, ¬ (p1.val + 1 = p2.val ∨ p2.val + 1 = p1.val))
  have hprod : ∀ A : Finset (Fin 10),
      prodP4 (maskOfCut A) =
        ((pathValid A 0) ×ˢ (pathValid A 1) ×ˢ (pathValid A 2) ×ˢ (pathValid A 3) ×ˢ (pathValid A 4)).card := by
    intro A
    simp only [Finset.card_product, prodP4]
    have hone : ∀ r : Fin 5,
        p4Count ((maskOfCut A &&& pathCutMask r 0) == 0)
                ((maskOfCut A &&& pathCutMask r 1) == 0)
                ((maskOfCut A &&& pathCutMask r 2) == 0)
                ((maskOfCut A &&& pathCutMask r 3) == 0) =
        (pathValid A r).card := by
      intro r
      rw [p4Count_eq_card]
      congr 1
      ext s
      simp only [pathValid, mem_filter, mem_powerset, subset_univ, true_and]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
      · intro p hp
        have hp1 := h1 p hp
        fin_cases p <;> simp only [p4Avail, beq_iff_eq] at hp1
        · exact (hand A r 0).mp hp1
        · exact (hand A r 1).mp hp1
        · exact (hand A r 2).mp hp1
        · exact (hand A r 3).mp hp1
      · intro p hp
        have hp1 := h1 p hp
        fin_cases p <;> simp only [p4Avail, beq_iff_eq]
        · exact (hand A r 0).mpr hp1
        · exact (hand A r 1).mpr hp1
        · exact (hand A r 2).mpr hp1
        · exact (hand A r 3).mpr hp1
    rw [hone 0, hone 1, hone 2, hone 3, hone 4]
    ring
  simp_rw [hprod]
  rw [← Finset.card_sigma]
  let cutOf (s : Finset (Fin 30)) : Finset (Fin 10) :=
    Finset.univ.filter fun k : Fin 10 => cutVert k ∈ s
  let pathOf (s : Finset (Fin 30)) (r : Fin 5) : Finset (Fin 4) :=
    Finset.univ.filter fun p : Fin 4 => pathVert r p ∈ s
  refine Finset.card_bij
    (fun s _ => ⟨cutOf s, (pathOf s 0, pathOf s 1, pathOf s 2, pathOf s 3, pathOf s 4)⟩)
    ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_powerset] at hs
    simp only [Finset.mem_sigma, mem_powerset, mem_product]
    have hok : ∀ r : Fin 5, pathOf s r ∈ pathValid (cutOf s) r := by
      intro r
      simp only [pathValid, mem_filter, mem_powerset, subset_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro p hp k hk hadj
        simp only [pathOf, cutOf, mem_filter, mem_univ, true_and] at hp hk
        exact hs.2 hp hk (G.ne_of_adj hadj) hadj
      · intro p1 hp1 p2 hp2 hstep
        simp only [pathOf, mem_filter, mem_univ, true_and] at hp1 hp2
        have hadj : G.Adj (pathVert r p1) (pathVert r p2) :=
          (hpath_adj r r p1 p2).mpr ⟨rfl, hstep⟩
        exact hs.2 hp1 hp2 (G.ne_of_adj hadj) hadj
    exact ⟨hU10 ▸ subset_univ _, hok 0, hok 1, hok 2, hok 3, hok 4⟩
  · intro s1 _ s2 _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
    rcases h with ⟨hA, h0, h1, h2, h3, h4⟩
    ext v
    cases heq : vertEquiv v with
    | inl k =>
      rw [← vertEquiv_inv_inl heq]
      simpa [cutOf] using Finset.ext_iff.mp hA k
    | inr rp =>
      rcases rp with ⟨r, p⟩
      rw [← vertEquiv_inv_inr heq]
      fin_cases r
      · simpa [pathOf] using Finset.ext_iff.mp h0 p
      · simpa [pathOf] using Finset.ext_iff.mp h1 p
      · simpa [pathOf] using Finset.ext_iff.mp h2 p
      · simpa [pathOf] using Finset.ext_iff.mp h3 p
      · simpa [pathOf] using Finset.ext_iff.mp h4 p
  · rintro ⟨A, ⟨P0, P1, P2, P3, P4⟩⟩ hmem
    simp only [Finset.mem_sigma, mem_powerset, mem_product] at hmem
    rcases hmem with ⟨_, hP0, hP1, hP2, hP3, hP4⟩
    let Pof : Fin 5 → Finset (Fin 4)
      | ⟨0, _⟩ => P0 | ⟨1, _⟩ => P1 | ⟨2, _⟩ => P2 | ⟨3, _⟩ => P3 | ⟨_, _⟩ => P4
    have hPof : ∀ r : Fin 5, Pof r ∈ pathValid A r := by
      rintro ⟨r, hr⟩
      match r, hr with
      | 0, _ => exact hP0
      | 1, _ => exact hP1
      | 2, _ => exact hP2
      | 3, _ => exact hP3
      | 4, _ => exact hP4
    let memS (v : Fin 30) : Bool :=
      match vertEquiv v with
      | Sum.inl k => decide (k ∈ A)
      | Sum.inr (r, p) => decide (p ∈ Pof r)
    let s : Finset (Fin 30) :=
      Finset.univ.filter fun v : Fin 30 => memS v = true
    have hcut : cutOf s = A := by
      ext k
      simp only [cutOf, s, memS, mem_filter, mem_univ, true_and, vertEquiv_cut, decide_eq_true_eq]
    have hpath : ∀ r : Fin 5, pathOf s r = Pof r := by
      intro r; ext p
      simp only [pathOf, s, memS, mem_filter, mem_univ, true_and, vertEquiv_path, decide_eq_true_eq]
    refine ⟨s, ?_, ?_⟩
    · simp only [mem_filter, mem_powerset]
      refine ⟨hU30 ▸ subset_univ s, ?_⟩
      intro x hx y hy _ hadj
      simp only [s, memS, Finset.mem_coe, mem_filter, mem_univ, true_and] at hx hy
      cases ex : vertEquiv x with
      | inl kx =>
        have hxv := vertEquiv_inv_inl ex
        rw [ex, decide_eq_true_eq] at hx; subst hxv
        cases ey : vertEquiv y with
        | inl ky =>
          have hyv := vertEquiv_inv_inl ey
          subst hyv; exact hcut_indep kx ky hadj
        | inr rpy =>
          rcases rpy with ⟨ry, py⟩
          have hyv := vertEquiv_inv_inr ey
          rw [ey, decide_eq_true_eq] at hy; subst hyv
          have hvy := (Finset.mem_filter.mp (hPof ry)).2.1 py hy kx hx
          exact hvy hadj.symm
      | inr rpx =>
        rcases rpx with ⟨rx, px⟩
        have hxv := vertEquiv_inv_inr ex
        rw [ex, decide_eq_true_eq] at hx; subst hxv
        cases ey : vertEquiv y with
        | inl ky =>
          have hyv := vertEquiv_inv_inl ey
          rw [ey, decide_eq_true_eq] at hy; subst hyv
          have hvx := (Finset.mem_filter.mp (hPof rx)).2.1 px hx ky hy
          exact hvx hadj
        | inr rpy =>
          rcases rpy with ⟨ry, py⟩
          have hyv := vertEquiv_inv_inr ey
          rw [ey, decide_eq_true_eq] at hy; subst hyv
          rcases (hpath_adj rx ry px py).mp hadj with ⟨rfl, hstep⟩
          exact (Finset.mem_filter.mp (hPof rx)).2.2 px hx py hy hstep
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq]
      exact ⟨hcut, hpath 0, hpath 1, hpath 2, hpath 3, hpath 4⟩

/-- Pure-kernel proof that `independentSetCount CubicGirthWitness.graph = 476187`. -/
theorem independentSetCount_tutteCoxeter :
    independentSetCount CubicGirthWitness.graph = 476187 :=
  independentSetCount_of_decomp CubicGirthWitness.graph Finset.univ rfl Finset.univ rfl
    cutVert_indep pathVert_adj_iff pathCutMask_spec

end CubicGirth
