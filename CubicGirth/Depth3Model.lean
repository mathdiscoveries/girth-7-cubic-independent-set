module

public import CubicGirth.LocalBall
public import CubicGirth.MassTransport
public import CubicGirth.Poly

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Unified depth-3 local-view model for cubic graphs of girth `≥ 7` (and `≥ 8`)

Defines the depth-3 oriented-edge side invariant `sideOf3 G I r s : Fin 6`, the 15 ordered
side pairs `(A, B)` with `A < B`, the 22-vertex depth-3 ball `ball3Finset B`, and the unified
pure-kernel local sum factorization `depth3_local_sum_eq` expressing the inner ball sum over
`S ∈ innerIndepSets G (ball3Finset B) J` purely in terms of the leaf configuration `(F, E')`
(available leaf bitmask `F` and induced cross-branch leaf-edge graph `E'` on `F`).

For `8 ≤ G.egirth`, `E'` is empty and the formula factors branch-by-branch into the 56 girth-8
polynomials. For `7 ≤ G.egirth`, `(F, E')` is admissible and `Aut(T_3)`-invariance reduces every
configuration to the canonical orbit table.
-/

/-! ### Canonical 6 side types and 15 ordered pairs -/

/-- Map an unordered pair `{a, b}` with `a, b ∈ {0, 1, 2}` to its canonical index in `Fin 6`:
`0:(0,0), 1:(0,1), 2:(0,2), 3:(1,1), 4:(1,2), 5:(2,2)`. -/
def pairCode (a b : ℕ) : Fin 6 :=
  match min a b, max a b with
  | 0, 0 => ⟨0, by decide⟩
  | 0, 1 => ⟨1, by decide⟩
  | 0, 2 => ⟨2, by decide⟩
  | 1, 1 => ⟨3, by decide⟩
  | 1, 2 => ⟨4, by decide⟩
  | _, _ => ⟨5, by decide⟩

theorem pairCode_comm (a b : ℕ) : pairCode a b = pairCode b a := by
  unfold pairCode
  rw [min_comm, max_comm]

/-- Encode a 2-element multiset of values in `{0, 1, 2}` via counts `(n0, n1)` of `0`s and `1`s. -/
def sideCodeFromCounts (n0 n1 : ℕ) : Fin 6 :=
  match n0, n1 with
  | 2, 0 => ⟨0, by decide⟩
  | 1, 1 => ⟨1, by decide⟩
  | 1, 0 => ⟨2, by decide⟩
  | 0, 2 => ⟨3, by decide⟩
  | 0, 1 => ⟨4, by decide⟩
  | _, _ => ⟨5, by decide⟩

theorem sideCodeFromCounts_two (a b : ℕ) (ha : a < 3) (hb : b < 3) :
    sideCodeFromCounts
      ((if a = 0 then 1 else 0) + (if b = 0 then 1 else 0))
      ((if a = 1 then 1 else 0) + (if b = 1 then 1 else 0)) = pairCode a b := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;> decide

/-- For an edge `r - c`, number of neighbors `d ≠ r` of `c` having no neighbor `e ≠ c` in `I`. -/
def mCount3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) (r c : Fin n) : ℕ :=
  (((G.neighborFinset c).erase r).filter (fun d =>
    ∀ e ∈ (G.neighborFinset d).erase c, e ∉ I)).card

theorem mCount3_lt_three {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (I : Finset (Fin n)) {r c : Fin n} (hrc : G.Adj r c) :
    mCount3 G I r c < 3 := by
  unfold mCount3
  have hr : r ∈ G.neighborFinset c := (G.mem_neighborFinset c r).mpr hrc.symm
  have hle : (((G.neighborFinset c).erase r).filter (fun d =>
      ∀ e ∈ (G.neighborFinset d).erase c, e ∉ I)).card ≤ 2 := by
    calc
      _ ≤ ((G.neighborFinset c).erase r).card := Finset.card_filter_le _ _
      _ = 2 := by rw [Finset.card_erase_of_mem hr, G.card_neighborFinset_eq_degree, hc c]
  omega

/-- Oriented-edge side type at depth 3: sorted pair of `mCount3 G I r c` over the two neighbors
`c ≠ s` of `r`, encoded canonically in `Fin 6` via counts of `0` and `1`. -/
def sideOf3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) (r s : Fin n) : Fin 6 :=
  let nb := (G.neighborFinset r).erase s
  let n0 := (nb.filter (fun c => mCount3 G I r c = 0)).card
  let n1 := (nb.filter (fun c => mCount3 G I r c = 1)).card
  sideCodeFromCounts n0 n1

/-- When `(G.neighborFinset r).erase s = {c0, c1}` with `c0 ≠ c1`, `sideOf3` equals
`pairCode (mCount3 G I r c0) (mCount3 G I r c1)`. -/
theorem sideOf3_eq_pairCode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (I : Finset (Fin n)) {r s c0 c1 : Fin n}
    (hc01 : c0 ≠ c1) (hrc0 : G.Adj r c0) (hrc1 : G.Adj r c1)
    (herase : (G.neighborFinset r).erase s = {c0, c1}) :
    sideOf3 G I r s = pairCode (mCount3 G I r c0) (mCount3 G I r c1) := by
  unfold sideOf3
  rw [herase]
  dsimp only
  have hcnt : ∀ k : ℕ,
      (({c0, c1} : Finset (Fin n)).filter (fun c => mCount3 G I r c = k)).card =
        (if mCount3 G I r c0 = k then 1 else 0) + (if mCount3 G I r c1 = k then 1 else 0) := by
    intro k
    rw [Finset.card_filter, Finset.sum_pair hc01]
  rw [hcnt 0, hcnt 1]
  exact sideCodeFromCounts_two _ _ (mCount3_lt_three G hc I hrc0) (mCount3_lt_three G hc I hrc1)

/-- The 15 ordered pairs `(A, B)` with `0 ≤ A < B < 6`, matching `tclp.PAIRS`. -/
def d3PairA : Fin 15 → Fin 6
  | ⟨0, _⟩  => ⟨0, by decide⟩ | ⟨1, _⟩  => ⟨0, by decide⟩ | ⟨2, _⟩  => ⟨0, by decide⟩
  | ⟨3, _⟩  => ⟨0, by decide⟩ | ⟨4, _⟩  => ⟨0, by decide⟩ | ⟨5, _⟩  => ⟨1, by decide⟩
  | ⟨6, _⟩  => ⟨1, by decide⟩ | ⟨7, _⟩  => ⟨1, by decide⟩ | ⟨8, _⟩  => ⟨1, by decide⟩
  | ⟨9, _⟩  => ⟨2, by decide⟩ | ⟨10, _⟩ => ⟨2, by decide⟩ | ⟨11, _⟩ => ⟨2, by decide⟩
  | ⟨12, _⟩ => ⟨3, by decide⟩ | ⟨13, _⟩ => ⟨3, by decide⟩ | ⟨14, _⟩ => ⟨4, by decide⟩

def d3PairB : Fin 15 → Fin 6
  | ⟨0, _⟩  => ⟨1, by decide⟩ | ⟨1, _⟩  => ⟨2, by decide⟩ | ⟨2, _⟩  => ⟨3, by decide⟩
  | ⟨3, _⟩  => ⟨4, by decide⟩ | ⟨4, _⟩  => ⟨5, by decide⟩ | ⟨5, _⟩  => ⟨2, by decide⟩
  | ⟨6, _⟩  => ⟨3, by decide⟩ | ⟨7, _⟩  => ⟨4, by decide⟩ | ⟨8, _⟩  => ⟨5, by decide⟩
  | ⟨9, _⟩  => ⟨3, by decide⟩ | ⟨10, _⟩ => ⟨4, by decide⟩ | ⟨11, _⟩ => ⟨5, by decide⟩
  | ⟨12, _⟩ => ⟨4, by decide⟩ | ⟨13, _⟩ => ⟨5, by decide⟩ | ⟨14, _⟩ => ⟨5, by decide⟩

/-! ### Leaf indexing `Fin 12` ↔ `(i : Fin 3, j : Fin 2, k : Fin 2)` -/

def leafIdx (i : Fin 3) (j k : Fin 2) : Fin 12 :=
  ⟨4 * i.val + 2 * j.val + k.val, by omega⟩

def leafBranch (l : Fin 12) : Fin 3 := ⟨l.val / 4, by omega⟩
def leafSub (l : Fin 12) : Fin 2 := ⟨(l.val % 4) / 2, by omega⟩
def leafBit (l : Fin 12) : Fin 2 := ⟨l.val % 2, by omega⟩

theorem leafIdx_inv (l : Fin 12) : leafIdx (leafBranch l) (leafSub l) (leafBit l) = l := by
  ext; dsimp [leafIdx, leafBranch, leafSub, leafBit]; omega

theorem leafBranch_idx (i : Fin 3) (j k : Fin 2) : leafBranch (leafIdx i j k) = i := by
  ext; dsimp [leafIdx, leafBranch]; omega

theorem leafSub_idx (i : Fin 3) (j k : Fin 2) : leafSub (leafIdx i j k) = j := by
  ext; dsimp [leafIdx, leafSub]; omega

theorem leafBit_idx (i : Fin 3) (j k : Fin 2) : leafBit (leafIdx i j k) = k := by
  ext; dsimp [leafIdx, leafBit]; omega

def Depth3Ball.leaf {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (B : Depth3Ball G v) (l : Fin 12) : Fin n :=
  B.x (leafBranch l) (leafSub l) (leafBit l)

theorem Depth3Ball.leaf_inj {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (B : Depth3Ball G v) : Function.Injective B.leaf := by
  intro l1 l2 h
  rcases B.x_disj _ _ _ _ _ _ h with ⟨h1, h2, h3⟩
  rw [← leafIdx_inv l1, ← leafIdx_inv l2, h1, h2, h3]

/-- The 22-vertex depth-3 ball vertex set. -/
def ball3Finset {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} (B : Depth3Ball G v) :
    Finset (Fin n) :=
  ball2Finset B.toDepth2Ball ∪ Finset.univ.image B.leaf

theorem mem_ball3Finset_iff {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (B : Depth3Ball G v) (z : Fin n) :
    z ∈ ball3Finset B ↔
      z = v ∨ (∃ i : Fin 3, z = B.u i) ∨
      (∃ i : Fin 3, ∃ j : Fin 2, z = B.w i j) ∨
      (∃ l : Fin 12, z = B.leaf l) := by
  simp only [ball3Finset, Finset.mem_union, mem_ball2Finset_iff, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((rfl | h1 | h2) | ⟨l, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))
  · rintro (rfl | h1 | h2 | ⟨l, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inl (Or.inr (Or.inr h2))
    · exact Or.inr ⟨l, rfl⟩

/-! ### Exact depth-3 leaf-configuration polynomials (works for both girth 8 and girth 7) -/

/-- Interior weight polynomials `(I(m), Iv(m))` for free-`w` counts `m0, m1, m2 ∈ {0, 1, 2}`:
`I(m) = ∏_i ((1 + t)^(m_i) + t) + t * ∏_i (1 + t)^(m_i)`,
`Iv(m) = t * ∏_i (1 + t)^(m_i)`. -/
def d3InteriorIv (m0 m1 m2 : ℕ) : List ℤ :=
  polyMul [0, 1] (polyPow [1, 1] (m0 + m1 + m2))

def d3InteriorI (m0 m1 m2 : ℕ) : List ℤ :=
  let b (m : ℕ) : List ℤ := polyAdd (polyPow [1, 1] m) [0, 1]
  polyAdd (polyMul (b m0) (polyMul (b m1) (b m2))) (d3InteriorIv m0 m1 m2)

theorem polyEvalInt_d3InteriorIv (m0 m1 m2 : ℕ) (t : ℝ) :
    polyEvalInt (d3InteriorIv m0 m1 m2) t = t * (1 + t) ^ (m0 + m1 + m2) := by
  unfold d3InteriorIv
  rw [polyEvalInt_mul, polyEvalInt_pow]
  have h01 : polyEvalInt [0, 1] t = t := by simp [polyEvalInt, Finset.sum_range_succ]
  have h11 : polyEvalInt [1, 1] t = 1 + t := by simp [polyEvalInt, Finset.sum_range_succ]
  rw [h01, h11]

theorem polyEvalInt_d3InteriorI (m0 m1 m2 : ℕ) (t : ℝ) :
    polyEvalInt (d3InteriorI m0 m1 m2) t =
      ((1 + t) ^ m0 + t) * ((1 + t) ^ m1 + t) * ((1 + t) ^ m2 + t) +
        t * (1 + t) ^ (m0 + m1 + m2) := by
  unfold d3InteriorI
  rw [polyEvalInt_add, polyEvalInt_mul, polyEvalInt_mul, polyEvalInt_d3InteriorIv]
  have h01 : polyEvalInt [0, 1] t = t := by simp [polyEvalInt, Finset.sum_range_succ]
  have h11 : polyEvalInt [1, 1] t = 1 + t := by simp [polyEvalInt, Finset.sum_range_succ]
  simp only [polyEvalInt_add, polyEvalInt_pow, h01, h11]
  ring

/-- Leaf configuration `(F, E)` on `Fin 12`:
`F : Fin 12 → Bool` marks leaves with no occupied neighbor outside `B_3(v)`,
`E : Fin 12 → Fin 12 → Bool` is a symmetric loopless adjacency on `Fin 12` (induced on `F`). -/
def leafFreeW (L : Fin 12 → Bool) (i : Fin 3) (j : Fin 2) : Bool :=
  !L (leafIdx i j 0) && !L (leafIdx i j 1)

def leafBranchM (L : Fin 12 → Bool) (i : Fin 3) : ℕ :=
  (if leafFreeW L i 0 then 1 else 0) + (if leafFreeW L i 1 then 1 else 0)

def leafUncovered (F : Fin 12 → Bool) (E : Fin 12 → Fin 12 → Bool)
    (L : Fin 12 → Bool) (l : Fin 12) : Bool :=
  F l && decide (∀ l' : Fin 12, (E l l' && L l') = false)

def leafUncovW (F : Fin 12 → Bool) (E : Fin 12 → Fin 12 → Bool)
    (L : Fin 12 → Bool) (i : Fin 3) (j : Fin 2) : ℕ :=
  (if leafUncovered F E L (leafIdx i j 0) then 1 else 0) +
  (if leafUncovered F E L (leafIdx i j 1) then 1 else 0)

def leafSideA (L : Fin 12 → Bool) (i : Fin 3) : Fin 6 :=
  match i with
  | ⟨0, _⟩ => pairCode (leafBranchM L 1) (leafBranchM L 2)
  | ⟨1, _⟩ => pairCode (leafBranchM L 0) (leafBranchM L 2)
  | ⟨2, _⟩ => pairCode (leafBranchM L 0) (leafBranchM L 1)

def leafSideB (F : Fin 12 → Bool) (E : Fin 12 → Fin 12 → Bool)
    (L : Fin 12 → Bool) (i : Fin 3) : Fin 6 :=
  pairCode (leafUncovW F E L i 0) (leafUncovW F E L i 1)

def leafEdgeDiff (F : Fin 12 → Bool) (E : Fin 12 → Fin 12 → Bool)
    (L : Fin 12 → Bool) (j : Fin 15) : ℝ :=
  ∑ i : Fin 3,
    ((if leafSideA L i = d3PairA j ∧ leafSideB F E L i = d3PairB j then (1 : ℝ) else 0) -
     (if leafSideA L i = d3PairB j ∧ leafSideB F E L i = d3PairA j then (1 : ℝ) else 0))

def leafCard (L : Fin 12 → Bool) : ℕ :=
  (Finset.univ.filter (fun l : Fin 12 => L l = true)).card

def isValidLeafSet (F : Fin 12 → Bool) (E : Fin 12 → Fin 12 → Bool) (L : Fin 12 → Bool) : Prop :=
  (∀ l, L l = true → F l = true) ∧
  (∀ l1 l2, L l1 = true → L l2 = true → E l1 l2 = false)

instance (F : Fin 12 → Bool) (E : Fin 12 → Fin 12 → Bool) (L : Fin 12 → Bool) :
    Decidable (isValidLeafSet F E L) := by
  unfold isValidLeafSet
  infer_instance

/-- Real-valued slack evaluation of configuration `(F, E)` at `(t, u, nu)`. -/
def configSlackReal (F : Fin 12 → Bool) (E : Fin 12 → Fin 12 → Bool)
    (t u : ℝ) (nu : Fin 15 → ℝ) : ℝ :=
  ∑ L ∈ Finset.univ.filter (isValidLeafSet F E),
    t ^ (leafCard L) *
      let m0 := leafBranchM L 0
      let m1 := leafBranchM L 1
      let m2 := leafBranchM L 2
      let im := polyEvalInt (d3InteriorI m0 m1 m2) t
      let iv := polyEvalInt (d3InteriorIv m0 m1 m2) t
      (u * im - iv - (∑ j : Fin 15, nu j * leafEdgeDiff F E L j) * im)

/-- Helper: the 10-vertex interior independent-set sum for fixed leaf occupancy `L`. -/
private theorem interior3_sum_eval (L : Fin 12 → Bool) (t C : ℝ) :
    (∑ q ∈ Finset.univ.filter (fun q : Bool × (Fin 3 → Bool) × (Fin 3 → Fin 2 → Bool) =>
        (∀ i, q.1 = true → q.2.1 i = false) ∧
        (∀ i j, q.2.1 i = true → q.2.2 i j = false) ∧
        (∀ i j, q.2.2 i j = true → leafFreeW L i j = true)),
      t ^ ((if q.1 then 1 else 0) +
           (Finset.univ.filter (fun i : Fin 3 => q.2.1 i = true)).card +
           ∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => q.2.2 i j = true)).card) *
        (C - if q.1 then (1 : ℝ) else 0)) =
    C * polyEvalInt (d3InteriorI (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t -
      polyEvalInt (d3InteriorIv (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t := by
  rw [polyEvalInt_d3InteriorI, polyEvalInt_d3InteriorIv]
  -- Split `q.1 = false` and `q.1 = true`, then factor across the 3 independent branches `i : Fin 3`!
  have hbranch0 : ∀ (i : Fin 3),
      (∑ b ∈ Finset.univ.filter (fun b : Bool × (Fin 2 → Bool) =>
          (∀ j, b.1 = true → b.2 j = false) ∧
          (∀ j, b.2 j = true → leafFreeW L i j = true)),
        t ^ ((if b.1 then 1 else 0) + (Finset.univ.filter (fun j : Fin 2 => b.2 j = true)).card)) =
      (1 + t) ^ (leafBranchM L i) + t := by
    intro i
    let e3 : (Bool × Bool × Bool) ≃ (Bool × (Fin 2 → Bool)) :=
      { toFun := fun ⟨u, w0, w1⟩ => (u, fun j => match j with | ⟨0, _⟩ => w0 | ⟨1, _⟩ => w1)
        invFun := fun ⟨u, w⟩ => (u, w 0, w 1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨u, w⟩ => by ext1; rfl; ext j; fin_cases j <;> rfl }
    rw [Finset.sum_filter, ← Equiv.sum_comp e3]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e3, Equiv.coe_fn_mk,
      Fin.forall_fin_two, Finset.card_filter, Fin.sum_univ_two, leafBranchM]
    cases h0 : leafFreeW L i 0 <;> cases h1 : leafFreeW L i 1 <;>
      (simp only [Bool.false_eq_true, Bool.true_eq_false, false_implies, true_implies,
        and_true, and_false, ↓reduceIte, zero_add, add_zero, pow_zero, pow_one]; try ring)
  have hbranch1 : ∀ (i : Fin 3),
      (∑ w ∈ Finset.univ.filter (fun w : Fin 2 → Bool =>
          ∀ j, w j = true → leafFreeW L i j = true),
        t ^ (Finset.univ.filter (fun j : Fin 2 => w j = true)).card) =
      (1 + t) ^ (leafBranchM L i) := by
    intro i
    let e2 : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun ⟨w0, w1⟩ j => match j with | ⟨0, _⟩ => w0 | ⟨1, _⟩ => w1
        invFun := fun w => (w 0, w 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun w => by ext j; fin_cases j <;> rfl }
    rw [Finset.sum_filter, ← Equiv.sum_comp e2]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e2, Equiv.coe_fn_mk,
      Fin.forall_fin_two, Finset.card_filter, Fin.sum_univ_two, leafBranchM]
    cases h0 : leafFreeW L i 0 <;> cases h1 : leafFreeW L i 1 <;>
      (simp only [Bool.false_eq_true, false_implies, true_implies,
        and_true, and_false, ↓reduceIte, zero_add, add_zero, pow_zero, pow_one]; try ring)
  -- Now split `q.1 = false` and `q.1 = true`
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  -- Part `sv = true`: `su` must be all `false`, leaving `sw` factoring over `Fin 3`
  have hpart_true :
      (∑ x : (Fin 3 → Bool) × (Fin 3 → Fin 2 → Bool),
        if ((∀ i, true = true → x.1 i = false) ∧
            (∀ i j, x.1 i = true → x.2 i j = false) ∧
            (∀ i j, x.2 i j = true → leafFreeW L i j = true))
        then t ^ ((if true then 1 else 0) +
                  (Finset.univ.filter (fun i : Fin 3 => x.1 i = true)).card +
                  ∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => x.2 i j = true)).card) *
          (C - if true then (1 : ℝ) else 0)
        else 0) =
      (C - 1) * (t * (1 + t) ^ (leafBranchM L 0 + leafBranchM L 1 + leafBranchM L 2)) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin 3 => false)]
    · simp only [Bool.false_eq_true, false_implies, implies_true, true_and,
        ite_true, Finset.filter_false, Finset.card_empty, add_zero]
      have hpull :
          (∑ sw : Fin 3 → Fin 2 → Bool,
            if ∀ i j, sw i j = true → leafFreeW L i j = true
            then t ^ (1 + ∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => sw i j = true)).card) * (C - 1)
            else 0) =
          (C - 1) * t *
            ∑ sw ∈ Fintype.piFinset (fun i : Fin 3 => Finset.univ.filter (fun w : Fin 2 → Bool =>
              ∀ j, w j = true → leafFreeW L i j = true)),
              ∏ i : Fin 3, t ^ (Finset.univ.filter (fun j : Fin 2 => sw i j = true)).card := by
        have hpi_eq :
            Fintype.piFinset (fun i : Fin 3 => Finset.univ.filter (fun w : Fin 2 → Bool =>
              ∀ j, w j = true → leafFreeW L i j = true)) =
            Finset.univ.filter (fun sw : Fin 3 → Fin 2 → Bool =>
              ∀ i j, sw i j = true → leafFreeW L i j = true) := by
          ext sw; simp [Fintype.mem_piFinset]
        rw [hpi_eq, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun sw _ => ?_
        split_ifs
        · rw [pow_add, pow_one, Finset.prod_pow_eq_pow_sum]; ring
        · ring
      rw [hpull, sum_piFinset_prod (f := fun (_ : Fin 3) (w : Fin 2 → Bool) =>
        t ^ (Finset.univ.filter (fun j : Fin 2 => w j = true)).card)]
      simp_rw [hbranch1]
      rw [Fin.prod_univ_three, ← pow_add, ← pow_add]
      ring
    · intro su _ hne
      refine Finset.sum_eq_zero fun sw _ => ?_
      have hfalse : ¬ (∀ i : Fin 3, su i = false) := by
        intro hall
        apply hne
        ext i; exact hall i
      simp [hfalse]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Part `sv = false`: `(su, sw)` factors over `i : Fin 3` via `Fin 3 → Bool × (Fin 2 → Bool)`
  have hpart_false :
      (∑ x : (Fin 3 → Bool) × (Fin 3 → Fin 2 → Bool),
        if ((∀ i, false = true → x.1 i = false) ∧
            (∀ i j, x.1 i = true → x.2 i j = false) ∧
            (∀ i j, x.2 i j = true → leafFreeW L i j = true))
        then t ^ ((if false then 1 else 0) +
                  (Finset.univ.filter (fun i : Fin 3 => x.1 i = true)).card +
                  ∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => x.2 i j = true)).card) *
          (C - if false then (1 : ℝ) else 0)
        else 0) =
      C * (((1 + t) ^ leafBranchM L 0 + t) * ((1 + t) ^ leafBranchM L 1 + t) *
           ((1 + t) ^ leafBranchM L 2 + t)) := by
    let eZip : (Fin 3 → Bool × (Fin 2 → Bool)) ≃ (Fin 3 → Bool) × (Fin 3 → Fin 2 → Bool) :=
      { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        invFun := fun ⟨su, sw⟩ i => (su i, sw i)
        left_inv := fun f => by ext i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.sum_comp eZip]
    dsimp only [eZip, Equiv.coe_fn_mk]
    have hpull :
        (∑ f : Fin 3 → Bool × (Fin 2 → Bool),
          if ((∀ i, false = true → (f i).1 = false) ∧
              (∀ i j, (f i).1 = true → (f i).2 j = false) ∧
              (∀ i j, (f i).2 j = true → leafFreeW L i j = true))
          then t ^ ((if false then 1 else 0) +
                    (Finset.univ.filter (fun i : Fin 3 => (f i).1 = true)).card +
                    ∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => (f i).2 j = true)).card) *
            (C - if false then (1 : ℝ) else 0)
          else 0) =
        C * ∑ f ∈ Fintype.piFinset (fun i : Fin 3 =>
              Finset.univ.filter (fun b : Bool × (Fin 2 → Bool) =>
                (∀ j, b.1 = true → b.2 j = false) ∧
                (∀ j, b.2 j = true → leafFreeW L i j = true))),
              ∏ i : Fin 3,
                t ^ ((if (f i).1 then 1 else 0) +
                     (Finset.univ.filter (fun j : Fin 2 => (f i).2 j = true)).card) := by
      have hpi_eq :
          Fintype.piFinset (fun i : Fin 3 =>
            Finset.univ.filter (fun b : Bool × (Fin 2 → Bool) =>
              (∀ j, b.1 = true → b.2 j = false) ∧
              (∀ j, b.2 j = true → leafFreeW L i j = true))) =
          Finset.univ.filter (fun f : Fin 3 → Bool × (Fin 2 → Bool) =>
            (∀ i, false = true → (f i).1 = false) ∧
            (∀ i j, (f i).1 = true → (f i).2 j = false) ∧
            (∀ i j, (f i).2 j = true → leafFreeW L i j = true)) := by
        ext f
        simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.false_eq_true, false_implies, implies_true]
        constructor
        · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
        · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
      rw [hpi_eq, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [Bool.false_eq_true, false_implies, implies_true, true_and, ↓reduceIte,
        zero_add, sub_zero]
      split_ifs
      · rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.card_filter]
        ring
      · ring
    rw [hpull, sum_piFinset_prod (f := fun (_ : Fin 3) (b : Bool × (Fin 2 → Bool)) =>
      t ^ ((if b.1 then 1 else 0) + (Finset.univ.filter (fun j : Fin 2 => b.2 j = true)).card))]
    simp_rw [hbranch0]
    rw [Fin.prod_univ_three]
  rw [hpart_true, hpart_false]
  ring

/-- Induced leaf configuration `(F_J, E'_J)` for a depth-3 ball `B` and outside independent set `J`:
`F_J l = true` iff leaf `l` has no neighbor in `J`;
`E'_J l1 l2 = true` iff both `l1, l2 ∈ F_J` and `G.Adj (B.leaf l1) (B.leaf l2)`. -/
def ballLeafF {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v : Fin n} (B : Depth3Ball G v) (J : Finset (Fin n)) : Fin 12 → Bool :=
  fun l => decide (∀ y ∈ J, ¬ G.Adj (B.leaf l) y)

def ballLeafE {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v : Fin n} (B : Depth3Ball G v) (J : Finset (Fin n)) : Fin 12 → Fin 12 → Bool :=
  fun l1 l2 => ballLeafF G B J l1 && ballLeafF G B J l2 && decide (G.Adj (B.leaf l1) (B.leaf l2))

private theorem depth3_local_sum_eq_aux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (v : Fin n) (B : Depth3Ball G v)
    (J : Finset (Fin n)) (hJ : J ∈ outerIndepSets G (ball3Finset B))
    (t u : ℝ) (nu : Fin 15 → ℝ)
    (UL : Finset (Fin 12 → Bool)) (hUL : UL = Finset.univ)
    (UQ : Finset (Bool × (Fin 3 → Bool) × (Fin 3 → Fin 2 → Bool))) (hUQ : UQ = Finset.univ)
    (UP : Finset ((Fin 12 → Bool) × Bool × (Fin 3 → Bool) × (Fin 3 → Fin 2 → Bool)))
    (hUP : UP = Finset.univ) :
    ∑ S ∈ innerIndepSets G (ball3Finset B) J,
      t ^ S.card *
        (u - (if v ∈ J ∪ S then (1 : ℝ) else 0) -
          ∑ j : Fin 15, nu j *
            ((edgeCountPair G (sideOf3 G) (J ∪ S) v (d3PairA j) (d3PairB j) : ℝ) -
             (edgeCountPair G (sideOf3 G) (J ∪ S) v (d3PairB j) (d3PairA j) : ℝ))) =
    configSlackReal (ballLeafF G B J) (ballLeafE G B J) t u nu := by
  have hmemL : ∀ L, L ∈ UL := fun L => by rw [hUL]; simp
  have hmemQ : ∀ q, q ∈ UQ := fun q => by rw [hUQ]; simp
  have hmemP : ∀ p, p ∈ UP := fun p => by rw [hUP]; simp
  let F := ballLeafF G B J
  let E := ballLeafE G B J
  have hJdisj : Disjoint J (ball3Finset B) := (Finset.mem_filter.mp hJ).2
  have hv_mem : v ∈ ball3Finset B := (mem_ball3Finset_iff B v).mpr (Or.inl rfl)
  have hu_mem : ∀ i : Fin 3, B.u i ∈ ball3Finset B :=
    fun i => (mem_ball3Finset_iff B _).mpr (Or.inr (Or.inl ⟨i, rfl⟩))
  have hw_mem : ∀ i j, B.w i j ∈ ball3Finset B :=
    fun i j => (mem_ball3Finset_iff B _).mpr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl⟩)))
  have hl_mem : ∀ l : Fin 12, B.leaf l ∈ ball3Finset B :=
    fun l => (mem_ball3Finset_iff B _).mpr (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))
  have hv_not_J : v ∉ J := Finset.disjoint_right.mp hJdisj hv_mem
  have hJ_nadj_v : ∀ y ∈ J, ¬ G.Adj v y := by
    intro y hy hadj
    rcases (B.adj_v_iff y).mp hadj with ⟨i, rfl⟩
    exact Finset.disjoint_left.mp hJdisj hy (hu_mem i)
  have hJ_nadj_u : ∀ i, ∀ y ∈ J, ¬ G.Adj (B.u i) y := by
    intro i y hy hadj
    rcases (B.adj_u_iff i y).mp hadj with rfl | ⟨j, rfl⟩
    · exact hv_not_J hy
    · exact Finset.disjoint_left.mp hJdisj hy (hw_mem i j)
  have hJ_nadj_w : ∀ i j, ∀ y ∈ J, ¬ G.Adj (B.w i j) y := by
    intro i j y hy hadj
    rcases (B.adj_w_iff i j y).mp hadj with rfl | ⟨k, rfl⟩
    · exact Finset.disjoint_left.mp hJdisj hy (hu_mem i)
    · have : B.x i j k = B.leaf (leafIdx i j k) := by
        simp [Depth3Ball.leaf, leafBranch_idx, leafSub_idx, leafBit_idx]
      rw [this] at hy
      exact Finset.disjoint_left.mp hJdisj hy (hl_mem (leafIdx i j k))
  -- Build a Finset inside `ball3Finset B` from `(L, sv, su, sw)`
  let mkSet (L : Fin 12 → Bool) (sv : Bool) (su : Fin 3 → Bool) (sw : Fin 3 → Fin 2 → Bool) :
      Finset (Fin n) :=
    (if sv then {v} else ∅) ∪
    (Finset.univ.filter (fun i : Fin 3 => su i = true)).image B.u ∪
    (Finset.univ.biUnion fun i : Fin 3 =>
      (Finset.univ.filter (fun j : Fin 2 => sw i j = true)).image (B.w i)) ∪
    (Finset.univ.filter (fun l : Fin 12 => L l = true)).image B.leaf
  have hmk_mem : ∀ L sv su sw z,
      z ∈ mkSet L sv su sw ↔
        (z = v ∧ sv = true) ∨
        (∃ i, z = B.u i ∧ su i = true) ∨
        (∃ i j, z = B.w i j ∧ sw i j = true) ∨
        (∃ l, z = B.leaf l ∧ L l = true) := by
    intro L sv su sw z
    dsimp [mkSet]
    cases sv <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_union, Finset.mem_singleton,
        Finset.notMem_empty, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, false_or, and_true, and_false]
    · constructor
      · rintro (((⟨i, hsu, rfl⟩ | ⟨i, j, hsw, rfl⟩) | ⟨l, hL, rfl⟩))
        · exact Or.inl ⟨i, rfl, hsu⟩
        · exact Or.inr (Or.inl ⟨i, j, rfl, hsw⟩)
        · exact Or.inr (Or.inr ⟨l, rfl, hL⟩)
      · rintro (⟨i, rfl, hsu⟩ | ⟨i, j, rfl, hsw⟩ | ⟨l, rfl, hL⟩)
        · exact Or.inl (Or.inl ⟨i, hsu, rfl⟩)
        · exact Or.inl (Or.inr ⟨i, j, hsw, rfl⟩)
        · exact Or.inr ⟨l, hL, rfl⟩
    · constructor
      · rintro ((((rfl | ⟨i, hsu, rfl⟩) | ⟨i, j, hsw, rfl⟩) | ⟨l, hL, rfl⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i, rfl, hsu⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨i, j, rfl, hsw⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨l, rfl, hL⟩))
      · rintro (rfl | ⟨i, rfl, hsu⟩ | ⟨i, j, rfl, hsw⟩ | ⟨l, rfl, hL⟩)
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr ⟨i, hsu, rfl⟩))
        · exact Or.inl (Or.inr ⟨i, j, hsw, rfl⟩)
        · exact Or.inr ⟨l, hL, rfl⟩
  have hmk_v : ∀ L sv su sw, v ∈ mkSet L sv su sw ↔ sv = true := by
    intro L sv su sw
    rw [hmk_mem]
    constructor
    · rintro (⟨_, h⟩ | ⟨i, h, _⟩ | ⟨i, j, h, _⟩ | ⟨l, h, _⟩)
      · exact h
      · exact absurd h (B.v_ne_u i)
      · exact absurd h.symm (B.w_ne_v i j)
      · exact absurd h.symm (B.x_ne_v _ _ _)
    · intro h; exact Or.inl ⟨rfl, h⟩
  have hmk_u : ∀ L sv su sw i, B.u i ∈ mkSet L sv su sw ↔ su i = true := by
    intro L sv su sw i
    rw [hmk_mem]
    constructor
    · rintro (⟨h, _⟩ | ⟨i', h, hsu⟩ | ⟨i', j', h, _⟩ | ⟨l, h, _⟩)
      · exact absurd h.symm (B.v_ne_u i)
      · rw [B.u_inj h]; exact hsu
      · exact absurd h.symm (B.w_ne_u i' j' i)
      · exact absurd h.symm (B.x_ne_u _ _ _ i)
    · intro h; exact Or.inr (Or.inl ⟨i, rfl, h⟩)
  have hmk_w : ∀ L sv su sw i j, B.w i j ∈ mkSet L sv su sw ↔ sw i j = true := by
    intro L sv su sw i j
    rw [hmk_mem]
    constructor
    · rintro (⟨h, _⟩ | ⟨i', h, _⟩ | ⟨i', j', h, hsw⟩ | ⟨l, h, _⟩)
      · exact absurd h (B.w_ne_v i j)
      · exact absurd h (B.w_ne_u i j i')
      · rcases B.w_disj i j i' j' h with ⟨rfl, rfl⟩; exact hsw
      · exact absurd h.symm (B.x_ne_w _ _ _ i j)
    · intro h; exact Or.inr (Or.inr (Or.inl ⟨i, j, rfl, h⟩))
  have hmk_l : ∀ L sv su sw l, B.leaf l ∈ mkSet L sv su sw ↔ L l = true := by
    intro L sv su sw l
    rw [hmk_mem]
    constructor
    · rintro (⟨h, _⟩ | ⟨i', h, _⟩ | ⟨i', j', h, _⟩ | ⟨l', h, hL⟩)
      · exact absurd h (B.x_ne_v _ _ _)
      · exact absurd h (B.x_ne_u _ _ _ i')
      · exact absurd h (B.x_ne_w _ _ _ i' j')
      · rw [B.leaf_inj h]; exact hL
    · intro h; exact Or.inr (Or.inr (Or.inr ⟨l, rfl, h⟩))
  have hmk_card : ∀ L sv su sw,
      (mkSet L sv su sw).card =
        (if sv then 1 else 0) +
        (Finset.univ.filter (fun i : Fin 3 => su i = true)).card +
        (∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => sw i j = true)).card) +
        leafCard L := by
    intro L sv su sw
    dsimp [mkSet, leafCard]
    have hd1 : Disjoint (if sv then ({v} : Finset (Fin n)) else ∅)
        ((Finset.univ.filter (fun i : Fin 3 => su i = true)).image B.u) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨i, _, rfl⟩
      cases sv
      · simp at hz1
      · simp only [ite_true, Finset.mem_singleton] at hz1; exact B.v_ne_u i hz1.symm
    have hd2 : Disjoint
        ((if sv then ({v} : Finset (Fin n)) else ∅) ∪
          (Finset.univ.filter (fun i : Fin 3 => su i = true)).image B.u)
        (Finset.univ.biUnion fun i : Fin 3 =>
          (Finset.univ.filter (fun j : Fin 2 => sw i j = true)).image (B.w i)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_biUnion.mp hz2 with ⟨i, _, hzi⟩
      rcases Finset.mem_image.mp hzi with ⟨j, _, rfl⟩
      rcases Finset.mem_union.mp hz1 with hvz | huz
      · cases sv
        · simp at hvz
        · simp only [ite_true, Finset.mem_singleton] at hvz; exact B.w_ne_v i j hvz
      · rcases Finset.mem_image.mp huz with ⟨i', _, hEq⟩; exact B.w_ne_u i j i' hEq.symm
    have hd3 : Disjoint
        (((if sv then ({v} : Finset (Fin n)) else ∅) ∪
          (Finset.univ.filter (fun i : Fin 3 => su i = true)).image B.u) ∪
          (Finset.univ.biUnion fun i : Fin 3 =>
            (Finset.univ.filter (fun j : Fin 2 => sw i j = true)).image (B.w i)))
        ((Finset.univ.filter (fun l : Fin 12 => L l = true)).image B.leaf) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨l, _, rfl⟩
      rcases Finset.mem_union.mp hz1 with h12 | hwz
      · rcases Finset.mem_union.mp h12 with hvz | huz
        · cases sv
          · simp at hvz
          · simp only [ite_true, Finset.mem_singleton] at hvz; exact B.x_ne_v _ _ _ hvz
        · rcases Finset.mem_image.mp huz with ⟨i', _, hEq⟩; exact B.x_ne_u _ _ _ i' hEq.symm
      · rcases Finset.mem_biUnion.mp hwz with ⟨i', _, hwi⟩
        rcases Finset.mem_image.mp hwi with ⟨j', _, hEq⟩; exact B.x_ne_w _ _ _ i' j' hEq.symm
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1]
    have hc1 : (if sv then ({v} : Finset (Fin n)) else ∅).card = if sv then 1 else 0 := by
      cases sv <;> simp
    have hc2 : ((Finset.univ.filter (fun i : Fin 3 => su i = true)).image B.u).card =
        (Finset.univ.filter (fun i : Fin 3 => su i = true)).card :=
      Finset.card_image_of_injective _ B.u_inj
    have hc3 :
        (Finset.univ.biUnion fun i : Fin 3 =>
          (Finset.univ.filter (fun j : Fin 2 => sw i j = true)).image (B.w i)).card =
        ∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => sw i j = true)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (B.w_inj i)
      · intro i1 _ i2 _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨j1, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨j2, _, hEq⟩
        exact hne (B.w_disj i2 j2 i1 j1 hEq).1.symm
    have hc4 : ((Finset.univ.filter (fun l : Fin 12 => L l = true)).image B.leaf).card =
        (Finset.univ.filter (fun l : Fin 12 => L l = true)).card :=
      Finset.card_image_of_injective _ B.leaf_inj
    rw [hc1, hc2, hc3, hc4]
  -- Exact evaluation of `sideOf3 G (J ∪ mkSet L sv su sw)` on `(v, B.u i)` and `(B.u i, v)`
  have hleaf_x : ∀ i j k, B.x i j k = B.leaf (leafIdx i j k) := fun i j k => by
    simp [Depth3Ball.leaf, leafBranch_idx, leafSub_idx, leafBit_idx]
  have hmCount_v_u : ∀ L sv su sw (a : Fin 3),
      mCount3 G (J ∪ mkSet L sv su sw) v (B.u a) = leafBranchM L a := by
    intro L sv su sw a
    unfold mCount3
    have her : (G.neighborFinset (B.u a)).erase v = {B.w a 0, B.w a 1} := by
      ext z
      simp only [Finset.mem_erase, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rw [B.adj_u_iff a z]
      constructor
      · rintro ⟨hne, rfl | ⟨j, rfl⟩⟩
        · exact absurd rfl hne
        · fin_cases j <;> simp
      · rintro (rfl | rfl)
        · exact ⟨B.w_ne_v a 0, Or.inr ⟨0, rfl⟩⟩
        · exact ⟨B.w_ne_v a 1, Or.inr ⟨1, rfl⟩⟩
    rw [her, Finset.card_filter, Finset.sum_pair (fun h => by
      have := B.w_inj a h; simp at this)]
    have hfree_w : ∀ j : Fin 2,
        (∀ e ∈ (G.neighborFinset (B.w a j)).erase (B.u a), e ∉ J ∪ mkSet L sv su sw) ↔
          leafFreeW L a j = true := by
      intro j
      have herw : (G.neighborFinset (B.w a j)).erase (B.u a) =
          {B.leaf (leafIdx a j 0), B.leaf (leafIdx a j 1)} := by
        ext z
        simp only [Finset.mem_erase, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rw [B.adj_w_iff a j z]
        constructor
        · rintro ⟨hne, rfl | ⟨k, rfl⟩⟩
          · exact absurd rfl hne
          · fin_cases k <;> simp [hleaf_x]
        · rintro (rfl | rfl)
          · exact ⟨by rw [← hleaf_x]; exact B.x_ne_u a j 0 a, Or.inr ⟨0, (hleaf_x a j 0).symm⟩⟩
          · exact ⟨by rw [← hleaf_x]; exact B.x_ne_u a j 1 a, Or.inr ⟨1, (hleaf_x a j 1).symm⟩⟩
      rw [herw]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        Finset.mem_union, not_or, leafFreeW, Bool.and_eq_true, Bool.not_eq_true']
      have h0J : B.leaf (leafIdx a j 0) ∉ J := Finset.disjoint_right.mp hJdisj (hl_mem _)
      have h1J : B.leaf (leafIdx a j 1) ∉ J := Finset.disjoint_right.mp hJdisj (hl_mem _)
      simp only [h0J, h1J, not_false_eq_true, true_and, hmk_l]
      cases L (leafIdx a j 0) <;> cases L (leafIdx a j 1) <;> simp
    simp only [hfree_w, leafBranchM]
  have hmCount_u_w : ∀ L sv su sw (hLvalid : isValidLeafSet F E L) (i : Fin 3) (j : Fin 2),
      mCount3 G (J ∪ mkSet L sv su sw) (B.u i) (B.w i j) = leafUncovW F E L i j := by
    intro L sv su sw hLvalid i j
    unfold mCount3
    have herw : (G.neighborFinset (B.w i j)).erase (B.u i) =
        {B.leaf (leafIdx i j 0), B.leaf (leafIdx i j 1)} := by
      ext z
      simp only [Finset.mem_erase, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rw [B.adj_w_iff i j z]
      constructor
      · rintro ⟨hne, rfl | ⟨k, rfl⟩⟩
        · exact absurd rfl hne
        · fin_cases k <;> simp [hleaf_x]
      · rintro (rfl | rfl)
        · exact ⟨by rw [← hleaf_x]; exact B.x_ne_u i j 0 i, Or.inr ⟨0, (hleaf_x i j 0).symm⟩⟩
        · exact ⟨by rw [← hleaf_x]; exact B.x_ne_u i j 1 i, Or.inr ⟨1, (hleaf_x i j 1).symm⟩⟩
    rw [herw, Finset.card_filter, Finset.sum_pair (fun h => by
      have := B.leaf_inj h; simp [leafIdx] at this)]
    have huncov : ∀ k : Fin 2,
        (∀ e ∈ (G.neighborFinset (B.leaf (leafIdx i j k))).erase (B.w i j),
          e ∉ J ∪ mkSet L sv su sw) ↔
        leafUncovered F E L (leafIdx i j k) = true := by
      intro k
      set l := leafIdx i j k
      have hbl : B.leaf l = B.x i j k := (hleaf_x i j k).symm
      constructor
      · intro hfree
        unfold leafUncovered
        rw [Bool.and_eq_true, decide_eq_true_eq]
        have hFl : F l = true := by
          dsimp [F, ballLeafF]
          rw [decide_eq_true_eq]
          intro y hy hadj
          have hmem : y ∈ (G.neighborFinset (B.leaf l)).erase (B.w i j) := by
            rw [Finset.mem_erase, G.mem_neighborFinset]
            exact ⟨fun h => Finset.disjoint_left.mp hJdisj hy (h ▸ hw_mem i j), hadj⟩
          exact hfree y hmem (Finset.mem_union_left _ hy)
        refine ⟨hFl, fun l' => ?_⟩
        rw [Bool.and_eq_false_iff]
        by_cases hLl' : L l' = true
        · left
          dsimp [E, ballLeafE]
          have hFl' : ballLeafF G B J l = true := hFl
          have hFl'' : ballLeafF G B J l' = true := hLvalid.1 l' hLl'
          rw [hFl', Bool.true_and, hFl'', Bool.true_and, decide_eq_false_iff_not]
          intro hadj
          have hmem : B.leaf l' ∈ (G.neighborFinset (B.leaf l)).erase (B.w i j) := by
            rw [Finset.mem_erase, G.mem_neighborFinset]
            exact ⟨B.x_ne_w _ _ _ i j, hadj⟩
          exact hfree (B.leaf l') hmem (Finset.mem_union_right J ((hmk_l L sv su sw l').mpr hLl'))
        · right; exact Bool.eq_false_iff.mpr hLl'
      · intro hunc e he heI
        unfold leafUncovered at hunc
        rw [Bool.and_eq_true, decide_eq_true_eq] at hunc
        rcases hunc with ⟨hFl, hnoE⟩
        rw [Finset.mem_erase, G.mem_neighborFinset] at he
        rcases Finset.mem_union.mp heI with heJ | heS
        · dsimp [F, ballLeafF] at hFl
          rw [decide_eq_true_eq] at hFl
          exact hFl e heJ he.2
        · rcases (hmk_mem L sv su sw e).mp heS with
              ⟨rfl, _⟩ | ⟨i', rfl, _⟩ | ⟨i', j', rfl, _⟩ | ⟨l', rfl, hLl'⟩
          · rw [hbl] at he; exact B.not_adj_vx i j k he.2.symm
          · rw [hbl] at he; exact B.not_adj_ux i' i j k he.2.symm
          · by_cases hij : i' = i ∧ j' = j
            · rcases hij with ⟨rfl, rfl⟩; exact he.1 rfl
            · rw [hbl] at he
              have hor : i' ≠ i ∨ j' ≠ j := not_and_or.mp hij
              exact B.not_adj_wx_ne i' j' i j k hor he.2.symm
          · have hno := hnoE l'
            rw [Bool.and_eq_false_iff] at hno
            rcases hno with hEfalse | hLfalse
            · dsimp [E, ballLeafE] at hEfalse
              have hFl' : ballLeafF G B J l = true := hFl
              have hFl'' : ballLeafF G B J l' = true := hLvalid.1 l' hLl'
              rw [hFl', hFl'', Bool.true_and, Bool.true_and,
                  decide_eq_false_iff_not] at hEfalse
              exact hEfalse he.2
            · exact Bool.false_ne_true (hLfalse.symm.trans hLl')
    simp only [huncov, leafUncovW]
  have hside3_vu : ∀ L sv su sw (i : Fin 3),
      sideOf3 G (J ∪ mkSet L sv su sw) v (B.u i) = leafSideA L i := by
    intro L sv su sw i
    fin_cases i
    · have her : (G.neighborFinset v).erase (B.u 0) = {B.u 1, B.u 2} := by
        ext z
        simp only [Finset.mem_erase, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rw [B.adj_v_iff z]
        constructor
        · rintro ⟨hne, ⟨a, rfl⟩⟩
          fin_cases a
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨fun h => by have := B.u_inj h; simp at this, ⟨1, rfl⟩⟩
          · exact ⟨fun h => by have := B.u_inj h; simp at this, ⟨2, rfl⟩⟩
      change sideOf3 G (J ∪ mkSet L sv su sw) v (B.u 0) = leafSideA L 0
      rw [sideOf3_eq_pairCode G hc _ (fun h => by have := B.u_inj h; simp at this)
          (B.adj_v_u 1) (B.adj_v_u 2) her, hmCount_v_u, hmCount_v_u]
      rfl
    · have her : (G.neighborFinset v).erase (B.u 1) = {B.u 0, B.u 2} := by
        ext z
        simp only [Finset.mem_erase, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rw [B.adj_v_iff z]
        constructor
        · rintro ⟨hne, ⟨a, rfl⟩⟩
          fin_cases a
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨fun h => by have := B.u_inj h; simp at this, ⟨0, rfl⟩⟩
          · exact ⟨fun h => by have := B.u_inj h; simp at this, ⟨2, rfl⟩⟩
      change sideOf3 G (J ∪ mkSet L sv su sw) v (B.u 1) = leafSideA L 1
      rw [sideOf3_eq_pairCode G hc _ (fun h => by have := B.u_inj h; simp at this)
          (B.adj_v_u 0) (B.adj_v_u 2) her, hmCount_v_u, hmCount_v_u]
      rfl
    · have her : (G.neighborFinset v).erase (B.u 2) = {B.u 0, B.u 1} := by
        ext z
        simp only [Finset.mem_erase, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rw [B.adj_v_iff z]
        constructor
        · rintro ⟨hne, ⟨a, rfl⟩⟩
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hne
        · rintro (rfl | rfl)
          · exact ⟨fun h => by have := B.u_inj h; simp at this, ⟨0, rfl⟩⟩
          · exact ⟨fun h => by have := B.u_inj h; simp at this, ⟨1, rfl⟩⟩
      change sideOf3 G (J ∪ mkSet L sv su sw) v (B.u 2) = leafSideA L 2
      rw [sideOf3_eq_pairCode G hc _ (fun h => by have := B.u_inj h; simp at this)
          (B.adj_v_u 0) (B.adj_v_u 1) her, hmCount_v_u, hmCount_v_u]
      rfl
  have hside3_uv : ∀ L sv su sw (hLvalid : isValidLeafSet F E L) (i : Fin 3),
      sideOf3 G (J ∪ mkSet L sv su sw) (B.u i) v = leafSideB F E L i := by
    intro L sv su sw hLvalid i
    have her : (G.neighborFinset (B.u i)).erase v = {B.w i 0, B.w i 1} := by
      ext z
      simp only [Finset.mem_erase, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rw [B.adj_u_iff i z]
      constructor
      · rintro ⟨hne, rfl | ⟨j, rfl⟩⟩
        · exact absurd rfl hne
        · fin_cases j <;> simp
      · rintro (rfl | rfl)
        · exact ⟨B.w_ne_v i 0, Or.inr ⟨0, rfl⟩⟩
        · exact ⟨B.w_ne_v i 1, Or.inr ⟨1, rfl⟩⟩
    rw [sideOf3_eq_pairCode G hc _ (fun h => by have := B.w_inj i h; simp at this)
        (B.adj_u_w i 0) (B.adj_u_w i 1) her,
        hmCount_u_w L sv su sw hLvalid i 0, hmCount_u_w L sv su sw hLvalid i 1]
    rfl
  have hedge3_eq : ∀ L sv su sw (hLvalid : isValidLeafSet F E L) (A B_s : Fin 6),
      edgeCountPair G (sideOf3 G) (J ∪ mkSet L sv su sw) v A B_s =
        (Finset.univ.filter (fun i : Fin 3 =>
          leafSideA L i = A ∧ leafSideB F E L i = B_s)).card := by
    intro L sv su sw hLvalid A B_s
    unfold edgeCountPair
    refine Finset.card_bij
      (fun z hz => Classical.choose ((B.adj_v_iff z).mp (Finset.mem_filter.mp hz).2.1))
      ?_ ?_ ?_
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨_, hadj, hs1, hs2⟩
      set i := Classical.choose ((B.adj_v_iff z).mp hadj)
      have hi_eq : z = B.u i := Classical.choose_spec ((B.adj_v_iff z).mp hadj)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [← hside3_vu L sv su sw i, ← hi_eq, hs1]
      · rw [← hside3_uv L sv su sw hLvalid i, ← hi_eq, hs2]
    · intro z1 hz1 z2 hz2 hEq
      have h1 := Classical.choose_spec ((B.adj_v_iff z1).mp (Finset.mem_filter.mp hz1).2.1)
      have h2 := Classical.choose_spec ((B.adj_v_iff z2).mp (Finset.mem_filter.mp hz2).2.1)
      rw [h1, h2, hEq]
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨B.u i, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, B.adj_v_u i,
          by rw [hside3_vu L sv su sw i]; exact hi.2.1,
          by rw [hside3_uv L sv su sw hLvalid i]; exact hi.2.2⟩
      · have hspec := Classical.choose_spec ((B.adj_v_iff (B.u i)).mp (B.adj_v_u i))
        exact B.u_inj hspec.symm
  -- Bijection between `innerIndepSets G (ball3Finset B) J` and valid tuples `(L, (sv, su, sw))`
  let validTuple (p : (Fin 12 → Bool) × Bool × (Fin 3 → Bool) × (Fin 3 → Fin 2 → Bool)) : Prop :=
    isValidLeafSet F E p.1 ∧
    (∀ i, p.2.1 = true → p.2.2.1 i = false) ∧
    (∀ i j, p.2.2.1 i = true → p.2.2.2 i j = false) ∧
    (∀ i j, p.2.2.2 i j = true → leafFreeW p.1 i j = true)
  have hbij :
      ∑ S ∈ innerIndepSets G (ball3Finset B) J,
        t ^ S.card *
          (u - (if v ∈ J ∪ S then (1 : ℝ) else 0) -
            ∑ j : Fin 15, nu j *
              ((edgeCountPair G (sideOf3 G) (J ∪ S) v (d3PairA j) (d3PairB j) : ℝ) -
               (edgeCountPair G (sideOf3 G) (J ∪ S) v (d3PairB j) (d3PairA j) : ℝ))) =
      ∑ p ∈ UP.filter validTuple,
        t ^ (mkSet p.1 p.2.1 p.2.2.1 p.2.2.2).card *
          (u - (if p.2.1 then (1 : ℝ) else 0) -
            ∑ j : Fin 15, nu j * leafEdgeDiff F E p.1 j) := by
    symm
    refine Finset.sum_nbij'
      (fun p => mkSet p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun S => (fun l => decide (B.leaf l ∈ S), decide (v ∈ S),
                 fun i => decide (B.u i ∈ S), fun i j => decide (B.w i j ∈ S)))
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨L, sv, su, sw⟩ hp
      rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨hLvalid, hsvu, hsuw, hswL⟩
      rw [innerIndepSets, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rcases (hmk_mem L sv su sw z).mp hz with
            ⟨rfl, _⟩ | ⟨i, rfl, _⟩ | ⟨i, j, rfl, _⟩ | ⟨l, rfl, _⟩
        · exact hv_mem
        · exact hu_mem i
        · exact hw_mem i j
        · exact hl_mem l
      · intro x hx y hy hne hadj
        rcases (hmk_mem L sv su sw x).mp (Finset.mem_coe.mp hx) with
            ⟨rfl, hx1⟩ | ⟨i1, rfl, hx1⟩ | ⟨i1, j1, rfl, hx1⟩ | ⟨l1, rfl, hx1⟩ <;>
        rcases (hmk_mem L sv su sw y).mp (Finset.mem_coe.mp hy) with
            ⟨rfl, hy1⟩ | ⟨i2, rfl, hy1⟩ | ⟨i2, j2, rfl, hy1⟩ | ⟨l2, rfl, hy1⟩
        · exact hne rfl
        · exact Bool.false_ne_true ((hsvu i2 hx1).symm.trans hy1)
        · exact B.not_adj_vw i2 j2 hadj
        · exact B.not_adj_vx _ _ _ hadj
        · exact Bool.false_ne_true ((hsvu i1 hy1).symm.trans hx1)
        · exact B.not_adj_uu i1 i2 hadj
        · by_cases hi : i1 = i2
          · subst hi; exact Bool.false_ne_true ((hsuw i1 j2 hx1).symm.trans hy1)
          · exact B.not_adj_uw_ne i1 i2 j2 hi hadj
        · exact B.not_adj_ux i1 _ _ _ hadj
        · exact B.not_adj_vw i1 j1 hadj.symm
        · by_cases hi : i2 = i1
          · subst hi; exact Bool.false_ne_true ((hsuw i2 j1 hy1).symm.trans hx1)
          · exact B.not_adj_uw_ne i2 i1 j1 hi hadj.symm
        · exact B.not_adj_ww i1 j1 i2 j2 hadj
        · by_cases hij : i1 = leafBranch l2 ∧ j1 = leafSub l2
          · rcases hij with ⟨rfl, rfl⟩
            have hfw := hswL (leafBranch l2) (leafSub l2) hx1
            simp only [leafFreeW, Bool.and_eq_true, Bool.not_eq_true'] at hfw
            have hl2 : l2 = leafIdx (leafBranch l2) (leafSub l2) (leafBit l2) := (leafIdx_inv l2).symm
            rw [hl2] at hy1
            have hk_cases : leafBit l2 = 0 ∨ leafBit l2 = 1 := by
              have hlt := (leafBit l2).isLt
              rcases (by omega : (leafBit l2).val = 0 ∨ (leafBit l2).val = 1) with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            rcases hk_cases with hk | hk
            · rw [hk] at hy1; exact Bool.false_ne_true (hfw.1.symm.trans hy1)
            · rw [hk] at hy1; exact Bool.false_ne_true (hfw.2.symm.trans hy1)
          · exact B.not_adj_wx_ne i1 j1 _ _ _ (not_and_or.mp hij) hadj
        · exact B.not_adj_vx _ _ _ hadj.symm
        · exact B.not_adj_ux i2 _ _ _ hadj.symm
        · by_cases hij : i2 = leafBranch l1 ∧ j2 = leafSub l1
          · rcases hij with ⟨rfl, rfl⟩
            have hfw := hswL (leafBranch l1) (leafSub l1) hy1
            simp only [leafFreeW, Bool.and_eq_true, Bool.not_eq_true'] at hfw
            have hl1 : l1 = leafIdx (leafBranch l1) (leafSub l1) (leafBit l1) := (leafIdx_inv l1).symm
            rw [hl1] at hx1
            have hk_cases : leafBit l1 = 0 ∨ leafBit l1 = 1 := by
              have hlt := (leafBit l1).isLt
              rcases (by omega : (leafBit l1).val = 0 ∨ (leafBit l1).val = 1) with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            rcases hk_cases with hk | hk
            · rw [hk] at hx1; exact Bool.false_ne_true (hfw.1.symm.trans hx1)
            · rw [hk] at hx1; exact Bool.false_ne_true (hfw.2.symm.trans hx1)
          · exact B.not_adj_wx_ne i2 j2 _ _ _ (not_and_or.mp hij) hadj.symm
        · have hEf := hLvalid.2 l1 l2 hx1 hy1
          dsimp [E, ballLeafE] at hEf
          have h1' : ballLeafF G B J l1 = true := hLvalid.1 l1 hx1
          have h2' : ballLeafF G B J l2 = true := hLvalid.1 l2 hy1
          rw [h1', h2', Bool.true_and, Bool.true_and,
              decide_eq_false_iff_not] at hEf
          exact hEf hadj
      · intro x hx y hy hadj
        rcases (hmk_mem L sv su sw x).mp hx with
            ⟨rfl, _⟩ | ⟨i, rfl, _⟩ | ⟨i, j, rfl, _⟩ | ⟨l, rfl, hL⟩
        · exact hJ_nadj_v y hy hadj
        · exact hJ_nadj_u i y hy hadj
        · exact hJ_nadj_w i j y hy hadj
        · have hFl := hLvalid.1 l hL
          dsimp [F, ballLeafF] at hFl
          rw [decide_eq_true_eq] at hFl
          exact hFl y hy hadj
    · intro S hS
      rw [innerIndepSets, Finset.mem_filter, Finset.mem_powerset] at hS
      rw [Finset.mem_filter]
      refine ⟨hmemP _, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro l hL
        rw [decide_eq_true_eq] at hL
        dsimp [F, ballLeafF]; rw [decide_eq_true_eq]
        exact fun y hy => hS.2.2 (B.leaf l) hL y hy
      · intro l1 l2 h1 h2
        rw [decide_eq_true_eq] at h1 h2
        dsimp [E, ballLeafE]
        have hnot : ¬ G.Adj (B.leaf l1) (B.leaf l2) := by
          intro hadj
          exact hS.2.1 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) (G.ne_of_adj hadj) hadj
        simp [hnot]
      · intro i hsv
        rw [decide_eq_true_eq] at hsv
        rw [decide_eq_false_iff_not]; intro hu
        exact hS.2.1 (Finset.mem_coe.mpr hsv) (Finset.mem_coe.mpr hu) (B.v_ne_u i) (B.adj_v_u i)
      · intro i j hsu
        rw [decide_eq_true_eq] at hsu
        rw [decide_eq_false_iff_not]; intro hw
        exact hS.2.1 (Finset.mem_coe.mpr hsu) (Finset.mem_coe.mpr hw)
          (B.w_ne_u i j i).symm (B.adj_u_w i j)
      · intro i j hsw
        rw [decide_eq_true_eq] at hsw
        simp only [leafFreeW, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · intro hl
          have hbl := (hleaf_x i j 0).symm
          exact hS.2.1 (Finset.mem_coe.mpr hsw) (Finset.mem_coe.mpr hl)
            (by rw [hbl]; exact (B.x_ne_w i j 0 i j).symm)
            (by rw [hbl]; exact B.adj_w_x i j 0)
        · intro hl
          have hbl := (hleaf_x i j 1).symm
          exact hS.2.1 (Finset.mem_coe.mpr hsw) (Finset.mem_coe.mpr hl)
            (by rw [hbl]; exact (B.x_ne_w i j 1 i j).symm)
            (by rw [hbl]; exact B.adj_w_x i j 1)
    · intro ⟨L, sv, su, sw⟩ _
      ext
      · simp [hmk_l]
      · simp [hmk_v]
      · simp [hmk_u]
      · simp [hmk_w]
    · intro S hS
      rw [innerIndepSets, Finset.mem_filter, Finset.mem_powerset] at hS
      ext z
      rw [hmk_mem]
      simp only [decide_eq_true_eq]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨i, rfl, h⟩ | ⟨i, j, rfl, h⟩ | ⟨l, rfl, h⟩) <;> exact h
      · intro hz
        rcases (mem_ball3Finset_iff B z).mp (hS.1 hz) with
            rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨l, rfl⟩
        · exact Or.inl ⟨rfl, hz⟩
        · exact Or.inr (Or.inl ⟨i, rfl, hz⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨i, j, rfl, hz⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨l, rfl, hz⟩))
    · intro ⟨L, sv, su, sw⟩ hp
      rw [Finset.mem_filter] at hp
      have hLvalid : isValidLeafSet F E L := hp.2.1
      have hv_iff : v ∈ J ∪ mkSet L sv su sw ↔ sv = true := by
        simp [hv_not_J, hmk_v]
      simp only [hv_iff]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hedge3_eq L sv su sw hLvalid (d3PairA j) (d3PairB j),
          hedge3_eq L sv su sw hLvalid (d3PairB j) (d3PairA j)]
      unfold leafEdgeDiff
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        ← Finset.sum_sub_distrib]
  rw [hbij]
  -- Split `Finset.univ.filter validTuple` into outer sum over `L ∈ Finset.univ.filter (isValidLeafSet F E)`
  -- and inner sum over `(sv, su, sw)`, then apply `interior3_sum_eval`!
  unfold configSlackReal
  rw [← hUL]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p.1)
    (t := UL.filter (isValidLeafSet F E))
    (fun p hp => Finset.mem_filter.mpr ⟨hmemL _, (Finset.mem_filter.mp hp).2.1⟩)]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hLvalid : isValidLeafSet F E L := (Finset.mem_filter.mp hL).2
  let C : ℝ := u - ∑ j : Fin 15, nu j * leafEdgeDiff F E L j
  have hinner :
      (∑ p ∈ (UP.filter validTuple).filter (fun p => p.1 = L),
        t ^ (mkSet p.1 p.2.1 p.2.2.1 p.2.2.2).card *
          (u - (if p.2.1 then (1 : ℝ) else 0) - ∑ j : Fin 15, nu j * leafEdgeDiff F E p.1 j)) =
      t ^ leafCard L *
        ∑ q ∈ UQ.filter (fun q : Bool × (Fin 3 → Bool) × (Fin 3 → Fin 2 → Bool) =>
            (∀ i, q.1 = true → q.2.1 i = false) ∧
            (∀ i j, q.2.1 i = true → q.2.2 i j = false) ∧
            (∀ i j, q.2.2 i j = true → leafFreeW L i j = true)),
          t ^ ((if q.1 then 1 else 0) +
               (Finset.univ.filter (fun i : Fin 3 => q.2.1 i = true)).card +
               ∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => q.2.2 i j = true)).card) *
            (C - if q.1 then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij'
      (fun p => p.2)
      (fun q => (L, q))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      rcases hp with ⟨⟨_, _, h1, h2, h3⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨hmemQ _, h1, h2, h3⟩
    · intro q hq
      rw [Finset.mem_filter] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmemP _, hLvalid, hq.2⟩, rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases p with ⟨L', q⟩
      have hL' : L' = L := hp.2
      subst hL'; rfl
    · intro q _; rfl
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases p with ⟨L', q⟩
      have hL' : L' = L := hp.2
      subst hL'
      rw [hmk_card, pow_add]
      dsimp [C]
      ring
  rw [hinner, hUQ, interior3_sum_eval L t C]
  dsimp [C]
  ring

/-- Master depth-3 local-sum factorization: for EVERY cubic graph `G` of girth `≥ 7`,
every `v`, `B : Depth3Ball G v`, and `J ∈ outerIndepSets G (ball3Finset B)`, the inner ball
sum equals `configSlackReal (ballLeafF G B J) (ballLeafE G B J) t u nu`. -/
theorem depth3_local_sum_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (v : Fin n) (B : Depth3Ball G v)
    (J : Finset (Fin n)) (hJ : J ∈ outerIndepSets G (ball3Finset B))
    (t u : ℝ) (nu : Fin 15 → ℝ) :
    ∑ S ∈ innerIndepSets G (ball3Finset B) J,
      t ^ S.card *
        (u - (if v ∈ J ∪ S then (1 : ℝ) else 0) -
          ∑ j : Fin 15, nu j *
            ((edgeCountPair G (sideOf3 G) (J ∪ S) v (d3PairA j) (d3PairB j) : ℝ) -
             (edgeCountPair G (sideOf3 G) (J ∪ S) v (d3PairB j) (d3PairA j) : ℝ))) =
    configSlackReal (ballLeafF G B J) (ballLeafE G B J) t u nu :=
  depth3_local_sum_eq_aux G hc v B J hJ t u nu Finset.univ rfl Finset.univ rfl Finset.univ rfl

end CubicGirth
