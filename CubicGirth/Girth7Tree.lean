module

public import CubicGirth.Girth7Aut

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Balanced tree lookup, fast `Aut(T_3)` bitmask actions, and O(1) refutation witnesses

Provides the pure-kernel infrastructure for the girth-7 `(F, E)` induction with 5,195 representatives:
- `BTree.get` makes one comparison per internal node along the lookup path.
  The balanced tables `canonTree` and `baseMapTree` have depths 13 and 12, respectively.
- `crossPairIdx` / `crossPairOfIdx` / `eBitSet`: `O(1)` closed-form cross-branch edge indexing.
- `applyPermF` / `applyPermE`: fast bitmask actions of `autOfNat code` proved equivalent to
  `Tree3Aut` pushforward on `FOfMask` / `EOfMask`.
- `isAdmissibleEdgeGraph_aut`: `Aut(T_3)` invariance of `isAdmissibleEdgeGraph`.
- `checkRefuteCode`: packed `O(1)` refutation witness checker proving `¬ isAdmissibleEdgeGraph`.
-/

/-! ### Binary tree lookup by split index -/

inductive BTree (α : Type*) where
  | leaf (v : α)
  | node (mid : ℕ) (left right : BTree α)

def BTree.get {α : Type*} : BTree α → ℕ → α
  | .leaf v, _ => v
  | .node mid l r, idx => if idx < mid then l.get idx else r.get idx

/-! ### `O(1)` closed-form cross-branch pair indexing -/

/-- Closed-form index in `0..47` of cross-branch pair `{a, b}` (`a, b < 12`, `a / 4 ≠ b / 4`),
or `48` if `a / 4 = b / 4`. Matches `crossPairs` in `Girth7Aut.lean`. -/
def crossPairIdx (a b : ℕ) : ℕ :=
  let x := min a b
  let y := max a b
  if x / 4 == y / 4 then 48
  else if x < 4 then 8 * x + (y - 4)
  else 32 + 4 * (x - 4) + (y - 8)

/-- Closed-form endpoints `(a, b)` (`a < b`, `a / 4 ≠ b / 4`) for edge bit `idx < 48`. -/
def crossPairOfIdx (idx : ℕ) : ℕ × ℕ :=
  if idx < 32 then (idx / 8, 4 + idx % 8)
  else (4 + (idx - 32) / 4, 8 + (idx - 32) % 4)

/-- `O(1)` edge-bit lookup on a 48-bit cross-branch mask `Emask`. -/
def eBitSet (Emask a b : ℕ) : Bool :=
  let idx := crossPairIdx a b
  idx < 48 && (((Emask >>> idx) &&& 1) == 1)

theorem crossPairs_get_eq (idx : Fin 48) :
    (crossPairs[idx.val]!.1.val, crossPairs[idx.val]!.2.val) = crossPairOfIdx idx.val := by
  fin_cases idx <;> decide

theorem crossPairIdx_ofIdx (idx : Fin 48) :
    crossPairIdx (crossPairOfIdx idx.val).1 (crossPairOfIdx idx.val).2 = idx.val := by
  fin_cases idx <;> decide

theorem crossPairOfIdx_lt (idx : Fin 48) :
    (crossPairOfIdx idx.val).1 < 12 ∧ (crossPairOfIdx idx.val).2 < 12 ∧
    (crossPairOfIdx idx.val).1 < (crossPairOfIdx idx.val).2 ∧
    (crossPairOfIdx idx.val).1 / 4 ≠ (crossPairOfIdx idx.val).2 / 4 := by
  fin_cases idx <;> decide

theorem crossPairIdx_comm (a b : ℕ) : crossPairIdx a b = crossPairIdx b a := by
  unfold crossPairIdx
  rw [min_comm, max_comm]

theorem crossPairIdx_lt_48_iff (a b : Fin 12) :
    crossPairIdx a.val b.val < 48 ↔ a.val / 4 ≠ b.val / 4 := by
  fin_cases a <;> fin_cases b <;> decide

theorem crossPairOfIdx_crossPairIdx (a b : Fin 12) (h : a.val / 4 ≠ b.val / 4) :
    crossPairOfIdx (crossPairIdx a.val b.val) = (min a.val b.val, max a.val b.val) := by
  fin_cases a <;> fin_cases b <;> simp_all [crossPairIdx, crossPairOfIdx]

theorem eBitSet_eq_EOfMask (Emask : ℕ) (l1 l2 : Fin 12) :
    eBitSet Emask l1.val l2.val = EOfMask Emask l1 l2 := by
  apply Bool.eq_iff_iff.mpr
  unfold eBitSet EOfMask
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hlt, hbit⟩
    refine ⟨crossPairIdx l1.val l2.val, hlt, hbit, ?_⟩
    have hneq : l1.val / 4 ≠ l2.val / 4 := (crossPairIdx_lt_48_iff l1 l2).mp hlt
    have hpair := crossPairs_get_eq ⟨crossPairIdx l1.val l2.val, hlt⟩
    rw [crossPairOfIdx_crossPairIdx l1 l2 hneq] at hpair
    rcases Prod.mk.inj hpair with ⟨h1, h2⟩
    by_cases hle : l1.val ≤ l2.val
    · left
      rw [min_eq_left hle] at h1
      rw [max_eq_right hle] at h2
      exact ⟨Fin.ext h1, Fin.ext h2⟩
    · right
      have hlt2 : l2.val ≤ l1.val := le_of_not_ge hle
      rw [min_eq_right hlt2] at h1
      rw [max_eq_left hlt2] at h2
      exact ⟨Fin.ext h1, Fin.ext h2⟩
  · rintro ⟨idx, hidx, hbit, hmatch⟩
    have hpair := crossPairs_get_eq ⟨idx, hidx⟩
    have hidx_eq : crossPairIdx l1.val l2.val = idx := by
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 := crossPairIdx_ofIdx ⟨idx, hidx⟩
        rw [← hpair] at h1; exact h1
      · have h1 := crossPairIdx_ofIdx ⟨idx, hidx⟩
        rw [← hpair, crossPairIdx_comm] at h1; exact h1
    rw [hidx_eq]
    exact ⟨hidx, hbit⟩

/-! ### Fast bitmask actions of `autOfNat code` -/

/-- Fast `Nat`-level leaf image under `autOfNat code`. -/
def applyLeafNat (code l : ℕ) : ℕ :=
  let piIdx := (code / 512) % 6
  let pjBits := (code / 64) % 8
  let pkBits := code % 64
  let i := l / 4
  let j := (l % 4) / 2
  let k := l % 2
  let i' :=
    match piIdx, i with
    | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2
    | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2
    | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
    | 4, 0 => 2 | 4, 1 => 0 | 4, _ => 1
    | _, 0 => 2 | _, 1 => 1 | _, _ => 0
  let pji := (pjBits >>> (2 - i)) &&& 1
  let pkij := (pkBits >>> (5 - (2 * i + j))) &&& 1
  let j' := if pji == 1 then 1 - j else j
  let k' := if pkij == 1 then 1 - k else k
  4 * i' + 2 * j' + k'

theorem applyLeafNat_eq (code : ℕ) (l : Fin 12) :
    applyLeafNat code l.val = ((autOfNat code).applyLeaf l).val := by
  have hpi : (code / 512) % 6 < 6 := Nat.mod_lt _ (by decide)
  unfold applyLeafNat autOfNat Tree3Aut.applyLeaf
  dsimp [perm3Equiv, perm3Fun, flipFin2, leafIdx, leafBranch, leafSub, leafBit]
  have h1 : ∀ a : Fin 6, ∀ b : Fin 3,
      (match a.val, b.val with
       | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2
       | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
       | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2
       | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
       | 4, 0 => 2 | 4, 1 => 0 | 4, _ => 1
       | _, 0 => 2 | _, 1 => 1 | _, _ => 0) = (perm3Fun a b).val := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have h1' := h1 ⟨(code / 512) % 6, hpi⟩ ⟨l.val / 4, by omega⟩
  dsimp [perm3Fun, Equiv.coe_fn_mk] at h1' ⊢
  rw [h1']
  split_ifs <;> rfl

/-- Pushforward of a 12-bit leaf mask `Fmask` under `autOfNat code`. -/
def applyPermF (code Fmask : ℕ) : ℕ :=
  let rec go (l acc : ℕ) : ℕ :=
    match l with
    | 0 => acc
    | l' + 1 =>
      let acc' := if ((Fmask >>> l') &&& 1) == 1 then acc ||| (1 <<< applyLeafNat code l') else acc
      go l' acc'
  go 12 0

/-- Pushforward of a 48-bit cross-branch edge mask `Emask` under `autOfNat code`. -/
def applyPermE (code Emask : ℕ) : ℕ :=
  let rec go (idx acc : ℕ) : ℕ :=
    match idx with
    | 0 => acc
    | idx' + 1 =>
      let acc' :=
        if ((Emask >>> idx') &&& 1) == 1 then
          let p := crossPairOfIdx idx'
          let a' := applyLeafNat code p.1
          let b' := applyLeafNat code p.2
          acc ||| (1 <<< crossPairIdx a' b')
        else acc
      go idx' acc'
  go 48 0

private theorem testBit_eq_shift_and (n k : ℕ) :
    n.testBit k = (((n >>> k) &&& 1) == 1) := by
  rw [Nat.testBit, Nat.and_one_is_mod]
  have hlt : (n >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (by omega : (n >>> k) % 2 = 0 ∨ (n >>> k) % 2 = 1) with h | h <;> simp [h]

private theorem testBit_one_shiftLeft_eq (a k : ℕ) :
    (1 <<< a).testBit k = decide (a = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = k
  · subst h; simp
  · simp only [h, decide_false]
    by_cases hle : a ≤ k
    · simp only [hle, decide_true, Bool.true_and]
      exact Bool.eq_false_iff.mpr fun hc => by
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hc; omega
    · simp [hle]

theorem FOfMask_eq_testBit (Fmask : ℕ) (l : Fin 12) :
    FOfMask Fmask l = Fmask.testBit l.val := by
  unfold FOfMask
  exact (testBit_eq_shift_and Fmask l.val).symm

private theorem applyPermF_go_testBit (code Fmask : ℕ) (n acc k : ℕ) :
    (applyPermF.go code Fmask n acc).testBit k =
      (acc.testBit k || (List.range n).any fun l =>
        Fmask.testBit l && decide (applyLeafNat code l = k)) := by
  induction n generalizing acc with
  | zero => simp [applyPermF.go]
  | succ m ih =>
    unfold applyPermF.go
    rw [ih, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    rw [← testBit_eq_shift_and]
    by_cases hf : Fmask.testBit m = true
    · simp only [hf, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft_eq, Bool.true_and]
      cases acc.testBit k <;> cases decide (applyLeafNat code m = k) <;> simp
    · simp only [Bool.not_eq_true] at hf
      simp [hf]

theorem FOfMask_applyPermF (code Fmask : ℕ) (l : Fin 12) :
    FOfMask (applyPermF code Fmask) l = FOfMask Fmask ((autOfNat code).symm.applyLeaf l) := by
  rw [FOfMask_eq_testBit, FOfMask_eq_testBit]
  unfold applyPermF
  rw [applyPermF_go_testBit, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨m, hm, hbit, heq⟩
    have hl : (autOfNat code).applyLeaf ⟨m, hm⟩ = l := by
      apply Fin.ext
      rw [← applyLeafNat_eq code ⟨m, hm⟩]
      exact heq
    have hm_eq : (autOfNat code).symm.applyLeaf l = ⟨m, hm⟩ := by
      rw [← hl, Tree3Aut.symm_apply_apply]
    rw [hm_eq]; exact hbit
  · intro hbit
    let m : Fin 12 := (autOfNat code).symm.applyLeaf l
    refine ⟨m.val, m.isLt, hbit, ?_⟩
    rw [applyLeafNat_eq code m]
    exact congrArg Fin.val ((autOfNat code).apply_symm_apply l)

private theorem applyPermE_go_testBit (code Emask : ℕ) (n acc k : ℕ) :
    (applyPermE.go code Emask n acc).testBit k =
      (acc.testBit k || (List.range n).any fun idx =>
        Emask.testBit idx &&
          decide (crossPairIdx (applyLeafNat code (crossPairOfIdx idx).1)
                               (applyLeafNat code (crossPairOfIdx idx).2) = k)) := by
  induction n generalizing acc with
  | zero => simp [applyPermE.go]
  | succ m ih =>
    unfold applyPermE.go
    rw [ih, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    rw [← testBit_eq_shift_and]
    by_cases he : Emask.testBit m = true
    · simp only [he, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft_eq, Bool.true_and]
      cases acc.testBit k <;>
        cases decide (crossPairIdx (applyLeafNat code (crossPairOfIdx m).1)
                                   (applyLeafNat code (crossPairOfIdx m).2) = k) <;> simp
    · simp only [Bool.not_eq_true] at he
      simp [he]

theorem Tree3Aut.same_branch_iff (σ : Tree3Aut) (a b : Fin 12) :
    (σ.applyLeaf a).val / 4 = (σ.applyLeaf b).val / 4 ↔ a.val / 4 = b.val / 4 := by
  have hbr : ∀ x : Fin 12, (σ.applyLeaf x).val / 4 = (σ.pi (leafBranch x)).val := by
    intro x
    have h := congrArg Fin.val (leafBranch_idx (σ.pi (leafBranch x))
      (flipFin2 (σ.pj (leafBranch x)) (leafSub x))
      (flipFin2 (σ.pk (leafBranch x) (leafSub x)) (leafBit x)))
    exact h
  rw [hbr a, hbr b, Fin.val_inj, σ.pi.injective.eq_iff]
  constructor
  · intro h; exact congrArg Fin.val h
  · intro h; exact Fin.ext h

theorem Tree3Aut.same_sub_iff (σ : Tree3Aut) (a b : Fin 12) :
    (σ.applyLeaf a).val / 2 = (σ.applyLeaf b).val / 2 ↔ a.val / 2 = b.val / 2 := by
  have hdiv2 : ∀ x y : Fin 12, x.val / 2 = y.val / 2 ↔ leafBranch x = leafBranch y ∧ leafSub x = leafSub y := by
    intro x y
    constructor
    · intro h; constructor <;> (ext; dsimp [leafBranch, leafSub]; omega)
    · rintro ⟨h1, h2⟩
      have h1' := congrArg Fin.val h1
      have h2' := congrArg Fin.val h2
      dsimp [leafBranch, leafSub] at h1' h2'
      omega
  rw [hdiv2, hdiv2]
  have hbr : ∀ x : Fin 12, leafBranch (σ.applyLeaf x) = σ.pi (leafBranch x) := by
    intro x; exact leafBranch_idx _ _ _
  have hsub : ∀ x : Fin 12, leafSub (σ.applyLeaf x) = flipFin2 (σ.pj (leafBranch x)) (leafSub x) := by
    intro x; exact leafSub_idx _ _ _
  rw [hbr a, hbr b, hsub a, hsub b, σ.pi.injective.eq_iff]
  constructor
  · rintro ⟨hb, hs⟩
    refine ⟨hb, ?_⟩
    rw [hb] at hs
    have := congrArg (flipFin2 (σ.pj (leafBranch b))) hs
    simpa [flipFin2_invol] using this
  · rintro ⟨hb, hs⟩
    rw [hb, hs]
    exact ⟨rfl, rfl⟩

theorem EOfMask_applyPermE (code Emask : ℕ) (l1 l2 : Fin 12) :
    EOfMask (applyPermE code Emask) l1 l2 =
      EOfMask Emask ((autOfNat code).symm.applyLeaf l1) ((autOfNat code).symm.applyLeaf l2) := by
  rw [← eBitSet_eq_EOfMask, ← eBitSet_eq_EOfMask]
  unfold eBitSet
  dsimp only
  rw [← testBit_eq_shift_and, ← testBit_eq_shift_and]
  let σ := autOfNat code
  let a := σ.symm.applyLeaf l1
  let b := σ.symm.applyLeaf l2
  have ha : σ.applyLeaf a = l1 := σ.apply_symm_apply l1
  have hb : σ.applyLeaf b = l2 := σ.apply_symm_apply l2
  have hbr : l1.val / 4 ≠ l2.val / 4 ↔ a.val / 4 ≠ b.val / 4 := by
    rw [← ha, ← hb, not_iff_not]
    exact σ.same_branch_iff a b
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [crossPairIdx_lt_48_iff, crossPairIdx_lt_48_iff, hbr]
  unfold applyPermE
  rw [applyPermE_go_testBit, Nat.zero_testBit, Bool.false_or]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hneq, idx, hidx, hbit, heq⟩
    refine ⟨hneq, ?_⟩
    have hidx_lt := crossPairOfIdx_lt ⟨idx, hidx⟩
    let u : Fin 12 := ⟨(crossPairOfIdx idx).1, hidx_lt.1⟩
    let v : Fin 12 := ⟨(crossPairOfIdx idx).2, hidx_lt.2.1⟩
    have hu_eq : applyLeafNat code (crossPairOfIdx idx).1 = (σ.applyLeaf u).val := applyLeafNat_eq code u
    have hv_eq : applyLeafNat code (crossPairOfIdx idx).2 = (σ.applyLeaf v).val := applyLeafNat_eq code v
    rw [hu_eq, hv_eq] at heq
    have huv_br : (σ.applyLeaf u).val / 4 ≠ (σ.applyLeaf v).val / 4 := by
      rw [ne_eq, σ.same_branch_iff]; exact hidx_lt.2.2.2
    have h12_br : l1.val / 4 ≠ l2.val / 4 := hbr.mpr hneq
    have hpair_eq := congrArg crossPairOfIdx heq
    rw [crossPairOfIdx_crossPairIdx (σ.applyLeaf u) (σ.applyLeaf v) huv_br,
        crossPairOfIdx_crossPairIdx l1 l2 h12_br] at hpair_eq
    have hset : (σ.applyLeaf u = l1 ∧ σ.applyLeaf v = l2) ∨ (σ.applyLeaf u = l2 ∧ σ.applyLeaf v = l1) := by
      rcases Prod.mk.inj hpair_eq with ⟨hmin, hmax⟩
      by_cases h1 : (σ.applyLeaf u).val ≤ (σ.applyLeaf v).val <;>
        by_cases h2 : l1.val ≤ l2.val
      · left; rw [min_eq_left h1, min_eq_left h2] at hmin; rw [max_eq_right h1, max_eq_right h2] at hmax
        exact ⟨Fin.ext hmin, Fin.ext hmax⟩
      · right; have h2' : l2.val ≤ l1.val := le_of_not_ge h2
        rw [min_eq_left h1, min_eq_right h2'] at hmin; rw [max_eq_right h1, max_eq_left h2'] at hmax
        exact ⟨Fin.ext hmin, Fin.ext hmax⟩
      · right; have h1' : (σ.applyLeaf v).val ≤ (σ.applyLeaf u).val := le_of_not_ge h1
        rw [min_eq_right h1', min_eq_left h2] at hmin; rw [max_eq_left h1', max_eq_right h2] at hmax
        exact ⟨Fin.ext hmax, Fin.ext hmin⟩
      · left; have h1' : (σ.applyLeaf v).val ≤ (σ.applyLeaf u).val := le_of_not_ge h1
        have h2' : l2.val ≤ l1.val := le_of_not_ge h2
        rw [min_eq_right h1', min_eq_right h2'] at hmin; rw [max_eq_left h1', max_eq_left h2'] at hmax
        exact ⟨Fin.ext hmax, Fin.ext hmin⟩
    have hab_idx : crossPairIdx a.val b.val = idx := by
      rcases hset with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · have hua : a = u := by dsimp [a]; rw [← hu1, σ.symm_apply_apply]
        have hvb : b = v := by dsimp [b]; rw [← hv2, σ.symm_apply_apply]
        rw [hua, hvb]; exact crossPairIdx_ofIdx ⟨idx, hidx⟩
      · have hub : b = u := by dsimp [b]; rw [← hu2, σ.symm_apply_apply]
        have hva : a = v := by dsimp [a]; rw [← hv1, σ.symm_apply_apply]
        rw [hva, hub, crossPairIdx_comm]; exact crossPairIdx_ofIdx ⟨idx, hidx⟩
    rw [hab_idx]; exact hbit
  · rintro ⟨hneq, hbit⟩
    have hlt : crossPairIdx a.val b.val < 48 := (crossPairIdx_lt_48_iff a b).mpr hneq
    refine ⟨hneq, crossPairIdx a.val b.val, hlt, hbit, ?_⟩
    rw [crossPairOfIdx_crossPairIdx a b hneq]
    by_cases hab_le : a.val ≤ b.val
    · rw [min_eq_left hab_le, max_eq_right hab_le, applyLeafNat_eq code a, applyLeafNat_eq code b, ha, hb]
    · have hba : b.val ≤ a.val := le_of_not_ge hab_le
      rw [min_eq_right hba, max_eq_left hba, applyLeafNat_eq code b, applyLeafNat_eq code a, ha, hb,
          crossPairIdx_comm]

/-! ### `Aut(T_3)` invariance of `isAdmissibleEdgeGraph` -/

theorem isAdmissibleEdgeGraph_aut (σ : Tree3Aut) {E : Fin 12 → Fin 12 → Bool}
    (hE : isAdmissibleEdgeGraph E) :
    isAdmissibleEdgeGraph (fun l1 l2 => E (σ.symm.applyLeaf l1) (σ.symm.applyLeaf l2)) := by
  rcases hE with ⟨hdeg, h2p, hdisj, hc3, hc4, hc5, hc6⟩
  have hbr : ∀ x y : Fin 12,
      (σ.symm.applyLeaf x).val / 4 = (σ.symm.applyLeaf y).val / 4 ↔ x.val / 4 = y.val / 4 :=
    fun x y => σ.symm.same_branch_iff x y
  have hsub : ∀ x y : Fin 12,
      (σ.symm.applyLeaf x).val / 2 = (σ.symm.applyLeaf y).val / 2 ↔ x.val / 2 = y.val / 2 :=
    fun x y => σ.symm.same_sub_iff x y
  have hinj : Function.Injective σ.symm.applyLeaf := σ.leafEquiv.symm.injective
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    have hcard :
        (Finset.univ.filter (fun l' : Fin 12 => E (σ.symm.applyLeaf l) (σ.symm.applyLeaf l') = true)).card =
        (Finset.univ.filter (fun l' : Fin 12 => E (σ.symm.applyLeaf l) l' = true)).card := by
      refine Finset.card_bij (fun l' _ => σ.symm.applyLeaf l') ?_ ?_ ?_
      · intro l' hl'; rw [Finset.mem_filter] at hl' ⊢; exact ⟨Finset.mem_univ _, hl'.2⟩
      · intro a _ b _ h; exact hinj h
      · intro l' hl'
        rw [Finset.mem_filter] at hl'
        refine ⟨σ.applyLeaf l', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply l'⟩
        rw [σ.symm_apply_apply]; exact hl'.2
    rw [hcard]; exact hdeg (σ.symm.applyLeaf l)
  · intro a b c hab hbc hac
    rw [ne_eq, ← hbr a c]
    exact h2p _ _ _ hab hbc (fun h => hac (hinj h))
  · intro a1 b1 a2 b2 h1 h2 hne1 hne2 hne3 hne4
    rw [← hsub a1 a2, ← hsub b1 b2]
    exact hdisj _ _ _ _ h1 h2 (fun h => hne1 (hinj h)) (fun h => hne2 (hinj h))
      (fun h => hne3 (hinj h)) (fun h => hne4 (hinj h))
  · intro v0 v1 v2 h01 h12 h20
    exact hc3 _ _ _ h01 h12 h20
  · intro v0 v1 v2 v3 h01 h12 h23 hnd
    have h := hc4 _ _ _ _ h01 h12 h23 (by simpa using hnd.map hinj)
    exact ⟨h.1, by rw [ne_eq, ← hsub v0 v3]; exact h.2⟩
  · intro v0 v1 v2 v3 v4 h01 h12 h23 h34 hnd
    have h := hc5 _ _ _ _ _ h01 h12 h23 h34 (by simpa using hnd.map hinj)
    exact ⟨h.1, by rw [ne_eq, ← hsub v0 v4]; exact h.2⟩
  · intro v0 v1 v2 v3 v4 v5 h01 h12 h23 h34 h45 hnd
    exact hc6 _ _ _ _ _ _ h01 h12 h23 h34 h45 (by simpa using hnd.map hinj)

/-! ### Bitmask conversion lemmas for real depth-3 balls -/

private theorem maskOfF_foldl_testBit (F : Fin 12 → Bool) (ls : List (Fin 12)) (acc : ℕ) (k : ℕ) :
    (ls.foldl (fun a l => if F l then a ||| (1 <<< l.val) else a) acc).testBit k =
      (acc.testBit k || ls.any fun l => F l && decide (l.val = k)) := by
  induction ls generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    cases hf : F hd
    · simp
    · simp only [Bool.true_and, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft_eq]
      cases acc.testBit k <;> cases decide (hd.val = k) <;> simp

theorem FOfMask_maskOfF (F : Fin 12 → Bool) : FOfMask (maskOfF F) = F := by
  funext l
  rw [FOfMask_eq_testBit]
  unfold maskOfF
  rw [maskOfF_foldl_testBit, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l', hl', heq⟩; rw [← Fin.ext heq]; exact hl'
  · intro h; exact ⟨l, h, rfl⟩

private theorem maskOfF_foldl_lt (F : Fin 12 → Bool) (ls : List (Fin 12)) (acc : ℕ)
    (hacc : acc < 4096) :
    ls.foldl (fun a l => if F l then a ||| (1 <<< l.val) else a) acc < 4096 := by
  induction ls generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    rw [List.foldl_cons]
    apply ih
    cases F hd
    · exact hacc
    · simp only [↓reduceIte]
      have h1 : 1 <<< hd.val < 4096 := by
        have hlt := hd.isLt
        rw [Nat.shiftLeft_eq, one_mul]
        calc 2 ^ hd.val < 2 ^ 12 := Nat.pow_lt_pow_right (by decide) hlt
          _ = 4096 := by decide
      exact Nat.or_lt_two_pow (n := 12) hacc h1

theorem maskOfF_lt (F : Fin 12 → Bool) : maskOfF F < 4096 :=
  maskOfF_foldl_lt F (List.finRange 12) 0 (by decide)

private theorem maskOfE_foldl_testBit (E : Fin 12 → Fin 12 → Bool) (ls : List ℕ) (acc k : ℕ) :
    (ls.foldl (fun a idx =>
      let p := crossPairs[idx]!
      if E p.1 p.2 then a ||| (1 <<< idx) else a) acc).testBit k =
      (acc.testBit k || ls.any fun idx => E crossPairs[idx]!.1 crossPairs[idx]!.2 && decide (idx = k)) := by
  induction ls generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    dsimp only
    cases he : E crossPairs[hd]!.1 crossPairs[hd]!.2
    · simp
    · simp only [Bool.true_and, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft_eq]
      cases acc.testBit k <;> cases decide (hd = k) <;> simp

theorem maskOfE_testBit (E : Fin 12 → Fin 12 → Bool) (idx : ℕ) (hidx : idx < 48) :
    (maskOfE E).testBit idx = E crossPairs[idx]!.1 crossPairs[idx]!.2 := by
  unfold maskOfE
  rw [maskOfE_foldl_testBit, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, he, rfl⟩; exact he
  · intro h; exact ⟨idx, hidx, h, rfl⟩

theorem EOfMask_maskOfE_ball {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (B : Depth3Ball G v) (J : Finset (Fin n)) :
    EOfMask (maskOfE (ballLeafE G B J)) = ballLeafE G B J := by
  funext l1 l2
  rw [← eBitSet_eq_EOfMask]
  unfold eBitSet
  dsimp only
  rw [← testBit_eq_shift_and]
  by_cases hbr : l1.val / 4 = l2.val / 4
  · have hnot : ¬ (crossPairIdx l1.val l2.val < 48) := by
      rw [crossPairIdx_lt_48_iff]; exact not_not.mpr hbr
    have hfalse : ballLeafE G B J l1 l2 = false := by
      simp only [ballLeafE, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right
      have hsame : leafBranch l1 = leafBranch l2 := by ext; dsimp [leafBranch]; exact hbr
      dsimp [Depth3Ball.leaf]
      rw [hsame]
      exact B.not_adj_xx_same_branch _ _ _ _ _
    simp [hnot, hfalse]
  · have hlt : crossPairIdx l1.val l2.val < 48 := (crossPairIdx_lt_48_iff l1 l2).mpr hbr
    simp only [hlt, decide_true, Bool.true_and]
    rw [maskOfE_testBit _ _ hlt]
    have hpair := crossPairs_get_eq ⟨crossPairIdx l1.val l2.val, hlt⟩
    rw [crossPairOfIdx_crossPairIdx l1 l2 hbr] at hpair
    rcases Prod.mk.inj hpair with ⟨h1, h2⟩
    by_cases hle : l1.val ≤ l2.val
    · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
      rw [Fin.ext h1, Fin.ext h2]
    · have hle' : l2.val ≤ l1.val := le_of_not_ge hle
      rw [min_eq_right hle'] at h1; rw [max_eq_left hle'] at h2
      rw [Fin.ext h1, Fin.ext h2]
      simp only [ballLeafE]
      have hsym : G.Adj (B.leaf l2) (B.leaf l1) ↔ G.Adj (B.leaf l1) (B.leaf l2) := G.adj_comm _ _
      simp only [hsym]
      cases ballLeafF G B J l1 <;> cases ballLeafF G B J l2 <;> simp

theorem ballLeafE_mask_endpoints_in_F {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (B : Depth3Ball G v) (J : Finset (Fin n)) :
    ∀ idx : ℕ, (maskOfE (ballLeafE G B J)).testBit idx = true →
      idx < 48 ∧
      (maskOfF (ballLeafF G B J)).testBit (crossPairOfIdx idx).1 = true ∧
      (maskOfF (ballLeafF G B J)).testBit (crossPairOfIdx idx).2 = true := by
  intro idx hbit
  have hlt : idx < 48 := by
    by_contra hge
    unfold maskOfE at hbit
    rw [maskOfE_foldl_testBit, Nat.zero_testBit, Bool.false_or] at hbit
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hbit
    rcases hbit with ⟨j, hj, _, rfl⟩
    omega
  rw [maskOfE_testBit _ _ hlt] at hbit
  have hpair := crossPairs_get_eq ⟨idx, hlt⟩
  have h1 : (crossPairOfIdx idx).1 = crossPairs[idx]!.1.val := (congrArg Prod.fst hpair).symm
  have h2 : (crossPairOfIdx idx).2 = crossPairs[idx]!.2.val := (congrArg Prod.snd hpair).symm
  simp only [ballLeafE, Bool.and_eq_true] at hbit
  rw [h1, h2]
  have hf1 : FOfMask (maskOfF (ballLeafF G B J)) crossPairs[idx]!.1 = true := by
    rw [FOfMask_maskOfF]; exact hbit.1.1
  have hf2 : FOfMask (maskOfF (ballLeafF G B J)) crossPairs[idx]!.2 = true := by
    rw [FOfMask_maskOfF]; exact hbit.1.2
  rw [FOfMask_eq_testBit] at hf1 hf2
  exact ⟨hlt, hf1, hf2⟩

/-! ### Packed `O(1)` refutation witnesses for non-admissible edge masks -/

/-- Decode and check a single packed `Nat` witness proving `¬ isAdmissibleEdgeGraph (EOfMask Emask)`:
low 3 bits = tag (`1=deg3, 2=path2, 3=disjSib, 4=cyc3, 5=path3Sib, 6=cyc6`),
followed by up to six 4-bit leaf indices `v0..v5 < 12`. -/
def checkRefuteCode (Emask wcode : ℕ) : Bool :=
  let tag := wcode &&& 7
  let v0 := (wcode >>> 3) &&& 15
  let v1 := (wcode >>> 7) &&& 15
  let v2 := (wcode >>> 11) &&& 15
  let v3 := (wcode >>> 15) &&& 15
  let v4 := (wcode >>> 19) &&& 15
  let v5 := (wcode >>> 23) &&& 15
  match tag with
  | 1 => -- deg3: v0 has 3 distinct neighbors v1, v2, v3
    v0 < 12 && v1 < 12 && v2 < 12 && v3 < 12 &&
    v1 != v2 && v1 != v3 && v2 != v3 &&
    eBitSet Emask v0 v1 && eBitSet Emask v0 v2 && eBitSet Emask v0 v3
  | 2 => -- path2: v0 - v1 - v2 with v0 ≠ v2 and v0/4 = v2/4
    v0 < 12 && v1 < 12 && v2 < 12 &&
    v0 != v2 && v0 / 4 == v2 / 4 &&
    eBitSet Emask v0 v1 && eBitSet Emask v1 v2
  | 3 => -- disjSib: disjoint edges (v0, v1), (v2, v3) with v0/2 = v2/2 ∧ v1/2 = v3/2
    v0 < 12 && v1 < 12 && v2 < 12 && v3 < 12 &&
    v0 != v2 && v0 != v3 && v1 != v2 && v1 != v3 &&
    v0 / 2 == v2 / 2 && v1 / 2 == v3 / 2 &&
    eBitSet Emask v0 v1 && eBitSet Emask v2 v3
  | 4 => -- cyc3: v0 - v1 - v2 - v0
    v0 < 12 && v1 < 12 && v2 < 12 &&
    eBitSet Emask v0 v1 && eBitSet Emask v1 v2 && eBitSet Emask v2 v0
  | 5 => -- path3Sib: simple 3-edge path v0-v1-v2-v3 with v0/2 = v3/2
    v0 < 12 && v1 < 12 && v2 < 12 && v3 < 12 &&
    v0 != v1 && v0 != v2 && v0 != v3 && v1 != v2 && v1 != v3 && v2 != v3 &&
    v0 / 2 == v3 / 2 &&
    eBitSet Emask v0 v1 && eBitSet Emask v1 v2 && eBitSet Emask v2 v3
  | 6 => -- cyc6: simple 6-cycle v0-v1-v2-v3-v4-v5-v0
    v0 < 12 && v1 < 12 && v2 < 12 && v3 < 12 && v4 < 12 && v5 < 12 &&
    v0 != v1 && v0 != v2 && v0 != v3 && v0 != v4 && v0 != v5 &&
    v1 != v2 && v1 != v3 && v1 != v4 && v1 != v5 &&
    v2 != v3 && v2 != v4 && v2 != v5 &&
    v3 != v4 && v3 != v5 && v4 != v5 &&
    eBitSet Emask v0 v1 && eBitSet Emask v1 v2 && eBitSet Emask v2 v3 &&
    eBitSet Emask v3 v4 && eBitSet Emask v4 v5 && eBitSet Emask v5 v0
  | _ => false

theorem not_isAdmissibleEdgeGraph_of_checkRefuteCode (Emask wcode : ℕ)
    (h : checkRefuteCode Emask wcode = true) :
    ¬ isAdmissibleEdgeGraph (EOfMask Emask) := by
  intro hadm
  rcases hadm with ⟨hdeg, h2p, hdisj, hc3, hc4, _, hc6⟩
  unfold checkRefuteCode at h
  dsimp only at h
  generalize (wcode &&& 7) = tag at h
  generalize ((wcode >>> 3) &&& 15) = v0 at h
  generalize ((wcode >>> 7) &&& 15) = v1 at h
  generalize ((wcode >>> 11) &&& 15) = v2 at h
  generalize ((wcode >>> 15) &&& 15) = v3 at h
  generalize ((wcode >>> 19) &&& 15) = v4 at h
  generalize ((wcode >>> 23) &&& 15) = v5 at h
  match tag with
  | 1 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h12⟩, h13⟩, h23⟩, he1⟩, he2⟩, he3⟩
    let l : Fin 12 := ⟨v0, h0⟩
    let a : Fin 12 := ⟨v1, h1⟩
    let b : Fin 12 := ⟨v2, h2⟩
    let c : Fin 12 := ⟨v3, h3⟩
    have he1' : EOfMask Emask l a = true := (eBitSet_eq_EOfMask Emask l a).symm.trans he1
    have he2' : EOfMask Emask l b = true := (eBitSet_eq_EOfMask Emask l b).symm.trans he2
    have he3' : EOfMask Emask l c = true := (eBitSet_eq_EOfMask Emask l c).symm.trans he3
    have hsub : ({a, b, c} : Finset (Fin 12)) ⊆
        Finset.univ.filter (fun l' : Fin 12 => EOfMask Emask l l' = true) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl | rfl
      · exact ⟨Finset.mem_univ _, he1'⟩
      · exact ⟨Finset.mem_univ _, he2'⟩
      · exact ⟨Finset.mem_univ _, he3'⟩
    have hab : a ≠ b := fun h => h12 (congrArg Fin.val h)
    have hac : a ≠ c := fun h => h13 (congrArg Fin.val h)
    have hbc : b ≠ c := fun h => h23 (congrArg Fin.val h)
    have hcard3 : ({a, b, c} : Finset (Fin 12)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
    have hle := Finset.card_le_card hsub
    have hle2 := hdeg l
    omega
  | 2 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h02⟩, hbr⟩, he1⟩, he2⟩
    let a : Fin 12 := ⟨v0, h0⟩
    let b : Fin 12 := ⟨v1, h1⟩
    let c : Fin 12 := ⟨v2, h2⟩
    exact h2p a b c
      ((eBitSet_eq_EOfMask Emask a b).symm.trans he1)
      ((eBitSet_eq_EOfMask Emask b c).symm.trans he2)
      (fun h => h02 (congrArg Fin.val h))
      hbr
  | 3 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h02⟩, h03⟩, h12⟩, h13⟩, hsA⟩, hsB⟩, he1⟩, he2⟩
    let a1 : Fin 12 := ⟨v0, h0⟩
    let b1 : Fin 12 := ⟨v1, h1⟩
    let a2 : Fin 12 := ⟨v2, h2⟩
    let b2 : Fin 12 := ⟨v3, h3⟩
    exact hdisj a1 b1 a2 b2
      ((eBitSet_eq_EOfMask Emask a1 b1).symm.trans he1)
      ((eBitSet_eq_EOfMask Emask a2 b2).symm.trans he2)
      (fun h => h02 (congrArg Fin.val h))
      (fun h => h03 (congrArg Fin.val h))
      (fun h => h12 (congrArg Fin.val h))
      (fun h => h13 (congrArg Fin.val h))
      ⟨hsA, hsB⟩
  | 4 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, he1⟩, he2⟩, he3⟩
    let a : Fin 12 := ⟨v0, h0⟩
    let b : Fin 12 := ⟨v1, h1⟩
    let c : Fin 12 := ⟨v2, h2⟩
    exact hc3 a b c
      ((eBitSet_eq_EOfMask Emask a b).symm.trans he1)
      ((eBitSet_eq_EOfMask Emask b c).symm.trans he2)
      ((eBitSet_eq_EOfMask Emask c a).symm.trans he3)
  | 5 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hsib⟩, he1⟩, he2⟩, he3⟩
    let a : Fin 12 := ⟨v0, h0⟩
    let b : Fin 12 := ⟨v1, h1⟩
    let c : Fin 12 := ⟨v2, h2⟩
    let d : Fin 12 := ⟨v3, h3⟩
    have hnd : ([a, b, c, d] : List (Fin 12)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨fun h => h01 (congrArg Fin.val h), fun h => h02 (congrArg Fin.val h),
              fun h => h03 (congrArg Fin.val h)⟩,
        ⟨fun h => h12 (congrArg Fin.val h), fun h => h13 (congrArg Fin.val h)⟩,
        fun h => h23 (congrArg Fin.val h)⟩
    exact (hc4 a b c d
      ((eBitSet_eq_EOfMask Emask a b).symm.trans he1)
      ((eBitSet_eq_EOfMask Emask b c).symm.trans he2)
      ((eBitSet_eq_EOfMask Emask c d).symm.trans he3) hnd).2 hsib
  | 6 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩,
      h01⟩, h02⟩, h03⟩, h04⟩, h05⟩, h12⟩, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩,
      he1⟩, he2⟩, he3⟩, he4⟩, he5⟩, he6⟩
    let x0 : Fin 12 := ⟨v0, h0⟩
    let x1 : Fin 12 := ⟨v1, h1⟩
    let x2 : Fin 12 := ⟨v2, h2⟩
    let x3 : Fin 12 := ⟨v3, h3⟩
    let x4 : Fin 12 := ⟨v4, h4⟩
    let x5 : Fin 12 := ⟨v5, h5⟩
    have hnd : ([x0, x1, x2, x3, x4, x5] : List (Fin 12)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨fun h => h01 (congrArg Fin.val h), fun h => h02 (congrArg Fin.val h),
              fun h => h03 (congrArg Fin.val h), fun h => h04 (congrArg Fin.val h),
              fun h => h05 (congrArg Fin.val h)⟩,
        ⟨fun h => h12 (congrArg Fin.val h), fun h => h13 (congrArg Fin.val h),
         fun h => h14 (congrArg Fin.val h), fun h => h15 (congrArg Fin.val h)⟩,
        ⟨fun h => h23 (congrArg Fin.val h), fun h => h24 (congrArg Fin.val h),
         fun h => h25 (congrArg Fin.val h)⟩,
        ⟨fun h => h34 (congrArg Fin.val h), fun h => h35 (congrArg Fin.val h)⟩,
        fun h => h45 (congrArg Fin.val h)⟩
    have hfalse := hc6 x0 x1 x2 x3 x4 x5
      ((eBitSet_eq_EOfMask Emask x0 x1).symm.trans he1)
      ((eBitSet_eq_EOfMask Emask x1 x2).symm.trans he2)
      ((eBitSet_eq_EOfMask Emask x2 x3).symm.trans he3)
      ((eBitSet_eq_EOfMask Emask x3 x4).symm.trans he4)
      ((eBitSet_eq_EOfMask Emask x4 x5).symm.trans he5) hnd
    have htrue : EOfMask Emask x5 x0 = true := (eBitSet_eq_EOfMask Emask x5 x0).symm.trans he6
    simp [hfalse] at htrue
  | 0 => simp at h
  | _ + 7 => simp at h

end CubicGirth
