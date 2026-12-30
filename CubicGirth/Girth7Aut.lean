module

public import CubicGirth.Depth3Model

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Tree automorphism group `Aut(T_3)` invariance and admissibility for girth `≥ 7`

Defines the 3,072-element automorphism group `Tree3Aut` of the depth-3 cubic tree `T_3`
acting on the 12 leaves `Fin 12`, proves that `configSlackReal` is invariant under every
`σ : Tree3Aut`, defines the 48 cross-branch leaf pairs and the 5-condition admissibility
predicate `isAdmissibleEdgeGraph`, and proves that for every cubic graph `G` with `7 ≤ G.egirth`,
the induced leaf configuration `(ballLeafF G B J, ballLeafE G B J)` is admissible.
-/

/-! ### Explicit `Tree3Aut` group (order 3,072 = 6 × 8 × 64) -/

/-- The 6 permutations of `Fin 3`, indexed by `Fin 6` in lexicographic order matching Python
`itertools.permutations(range(3))`. -/
def perm3Fun (idx : Fin 6) : Fin 3 → Fin 3 :=
  match idx.val with
  | 0 => fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 2
  | 1 => fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 1
  | 2 => fun i => match i.val with | 0 => 1 | 1 => 0 | _ => 2
  | 3 => fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 0
  | 4 => fun i => match i.val with | 0 => 2 | 1 => 0 | _ => 1
  | _ => fun i => match i.val with | 0 => 2 | 1 => 1 | _ => 0

def perm3InvIdx (idx : Fin 6) : Fin 6 :=
  match idx.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨3, by decide⟩
  | _ => ⟨5, by decide⟩

theorem perm3_left_inv (idx : Fin 6) (i : Fin 3) :
    perm3Fun (perm3InvIdx idx) (perm3Fun idx i) = i := by
  fin_cases idx <;> fin_cases i <;> decide

theorem perm3_right_inv (idx : Fin 6) (i : Fin 3) :
    perm3Fun idx (perm3Fun (perm3InvIdx idx) i) = i := by
  fin_cases idx <;> fin_cases i <;> decide

def perm3Equiv (idx : Fin 6) : Equiv.Perm (Fin 3) :=
  { toFun := perm3Fun idx
    invFun := perm3Fun (perm3InvIdx idx)
    left_inv := perm3_left_inv idx
    right_inv := perm3_right_inv idx }

def flipFin2 (b : Bool) (j : Fin 2) : Fin 2 :=
  if b then ⟨1 - j.val, by omega⟩ else j

theorem flipFin2_invol (b : Bool) (j : Fin 2) : flipFin2 b (flipFin2 b j) = j := by
  cases b <;> fin_cases j <;> decide

/-- Element of `Aut(T_3)` acting on the 12 leaves:
`pi` permutes the 3 branches, `pj i` swaps the two `w`-subtrees of branch `i`,
and `pk i j` swaps the two leaves under `w i j`. -/
structure Tree3Aut where
  pi : Equiv.Perm (Fin 3)
  pj : Fin 3 → Bool
  pk : Fin 3 → Fin 2 → Bool

/-- Decode a compact index `code ∈ 0..3071` matching `build_aut_t3()` in Python:
`code = pi_idx * 512 + pj_bits * 64 + pk_bits`. -/
def autOfNat (code : ℕ) : Tree3Aut :=
  let piIdx : Fin 6 := ⟨(code / 512) % 6, Nat.mod_lt _ (by decide)⟩
  let pjBits := (code / 64) % 8
  let pkBits := code % 64
  { pi := perm3Equiv piIdx
    pj := fun i => ((pjBits >>> (2 - i.val)) &&& 1) == 1
    pk := fun i j => ((pkBits >>> (5 - (2 * i.val + j.val))) &&& 1) == 1 }

def Tree3Aut.applyLeaf (σ : Tree3Aut) (l : Fin 12) : Fin 12 :=
  let i := leafBranch l
  let j := leafSub l
  let k := leafBit l
  leafIdx (σ.pi i) (flipFin2 (σ.pj i) j) (flipFin2 (σ.pk i j) k)

def Tree3Aut.symm (σ : Tree3Aut) : Tree3Aut :=
  { pi := σ.pi.symm
    pj := fun i' => σ.pj (σ.pi.symm i')
    pk := fun i' j' => σ.pk (σ.pi.symm i') (flipFin2 (σ.pj (σ.pi.symm i')) j') }

def Tree3Aut.comp (σ2 σ1 : Tree3Aut) : Tree3Aut :=
  { pi := σ1.pi.trans σ2.pi
    pj := fun i => xor (σ1.pj i) (σ2.pj (σ1.pi i))
    pk := fun i j => xor (σ1.pk i j) (σ2.pk (σ1.pi i) (flipFin2 (σ1.pj i) j)) }

theorem Tree3Aut.symm_apply_apply (σ : Tree3Aut) (l : Fin 12) :
    σ.symm.applyLeaf (σ.applyLeaf l) = l := by
  dsimp [Tree3Aut.applyLeaf, Tree3Aut.symm]
  simp only [leafBranch_idx, leafSub_idx, leafBit_idx, Equiv.symm_apply_apply, flipFin2_invol]
  exact leafIdx_inv l

theorem Tree3Aut.apply_symm_apply (σ : Tree3Aut) (l : Fin 12) :
    σ.applyLeaf (σ.symm.applyLeaf l) = l := by
  dsimp [Tree3Aut.applyLeaf, Tree3Aut.symm]
  simp only [leafBranch_idx, leafSub_idx, leafBit_idx, Equiv.apply_symm_apply, flipFin2_invol]
  exact leafIdx_inv l

def Tree3Aut.leafEquiv (σ : Tree3Aut) : Equiv.Perm (Fin 12) :=
  { toFun := σ.applyLeaf
    invFun := σ.symm.applyLeaf
    left_inv := σ.symm_apply_apply
    right_inv := σ.apply_symm_apply }

theorem flipFin2_xor (b1 b2 : Bool) (j : Fin 2) :
    flipFin2 (xor b1 b2) j = flipFin2 b2 (flipFin2 b1 j) := by
  cases b1 <;> cases b2 <;> fin_cases j <;> decide

theorem Tree3Aut.comp_applyLeaf (σ2 σ1 : Tree3Aut) (l : Fin 12) :
    (σ2.comp σ1).applyLeaf l = σ2.applyLeaf (σ1.applyLeaf l) := by
  dsimp [Tree3Aut.comp, Tree3Aut.applyLeaf]
  simp only [leafBranch_idx, leafSub_idx, leafBit_idx, flipFin2_xor]

theorem Tree3Aut.applyLeaf_idx (σ : Tree3Aut) (i : Fin 3) (j k : Fin 2) :
    σ.applyLeaf (leafIdx i j k) =
      leafIdx (σ.pi i) (flipFin2 (σ.pj i) j) (flipFin2 (σ.pk i j) k) := by
  simp [Tree3Aut.applyLeaf, leafBranch_idx, leafSub_idx, leafBit_idx]

/-! ### Invariance of `configSlackReal` under every `σ : Tree3Aut` -/

theorem configSlackReal_aut (σ : Tree3Aut) (F : Fin 12 → Bool) (E : Fin 12 → Fin 12 → Bool)
    (t u : ℝ) (nu : Fin 15 → ℝ) :
    configSlackReal (fun l => F (σ.symm.applyLeaf l))
      (fun l1 l2 => E (σ.symm.applyLeaf l1) (σ.symm.applyLeaf l2)) t u nu =
    configSlackReal F E t u nu := by
  let F' : Fin 12 → Bool := fun l => F (σ.symm.applyLeaf l)
  let E' : Fin 12 → Fin 12 → Bool := fun l1 l2 => E (σ.symm.applyLeaf l1) (σ.symm.applyLeaf l2)
  let mapL (L : Fin 12 → Bool) : Fin 12 → Bool := fun l => L (σ.symm.applyLeaf l)
  let invL (L' : Fin 12 → Bool) : Fin 12 → Bool := fun l => L' (σ.applyLeaf l)
  have hvalid : ∀ L, isValidLeafSet F' E' (mapL L) ↔ isValidLeafSet F E L := by
    intro L
    unfold isValidLeafSet
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun l hl => ?_, fun l1 l2 h1' h2' => ?_⟩
      · have := h1 (σ.applyLeaf l) (by dsimp [mapL]; rwa [σ.symm_apply_apply])
        dsimp [F'] at this; rwa [σ.symm_apply_apply] at this
      · have := h2 (σ.applyLeaf l1) (σ.applyLeaf l2)
          (by dsimp [mapL]; rwa [σ.symm_apply_apply])
          (by dsimp [mapL]; rwa [σ.symm_apply_apply])
        dsimp [E'] at this; rwa [σ.symm_apply_apply, σ.symm_apply_apply] at this
    · rintro ⟨h1, h2⟩
      exact ⟨fun l hl => h1 _ hl, fun l1 l2 hl1 hl2 => h2 _ _ hl1 hl2⟩
  have hfree : ∀ L (i : Fin 3) (j : Fin 2),
      leafFreeW (mapL L) (σ.pi i) (flipFin2 (σ.pj i) j) = leafFreeW L i j := by
    intro L i j
    unfold leafFreeW mapL
    cases hpk : σ.pk i j
    · have h0 : σ.symm.applyLeaf (leafIdx (σ.pi i) (flipFin2 (σ.pj i) j) 0) = leafIdx i j 0 := by
        have := σ.symm_apply_apply (leafIdx i j 0)
        simpa [Tree3Aut.applyLeaf_idx, flipFin2, hpk] using this
      have h1 : σ.symm.applyLeaf (leafIdx (σ.pi i) (flipFin2 (σ.pj i) j) 1) = leafIdx i j 1 := by
        have := σ.symm_apply_apply (leafIdx i j 1)
        simpa [Tree3Aut.applyLeaf_idx, flipFin2, hpk] using this
      rw [h0, h1]
    · have h0 : σ.symm.applyLeaf (leafIdx (σ.pi i) (flipFin2 (σ.pj i) j) 0) = leafIdx i j 1 := by
        have := σ.symm_apply_apply (leafIdx i j 1)
        simpa [Tree3Aut.applyLeaf_idx, flipFin2, hpk] using this
      have h1 : σ.symm.applyLeaf (leafIdx (σ.pi i) (flipFin2 (σ.pj i) j) 1) = leafIdx i j 0 := by
        have := σ.symm_apply_apply (leafIdx i j 0)
        simpa [Tree3Aut.applyLeaf_idx, flipFin2, hpk] using this
      rw [h0, h1, Bool.and_comm]
  have hbranchM : ∀ L (i : Fin 3), leafBranchM (mapL L) (σ.pi i) = leafBranchM L i := by
    intro L i
    unfold leafBranchM
    cases hpj : σ.pj i
    · have h0 := hfree L i 0; have h1 := hfree L i 1
      simp only [hpj, flipFin2, Bool.false_eq_true, ↓reduceIte] at h0 h1
      rw [h0, h1]
    · have h0 := hfree L i 0; have h1 := hfree L i 1
      simp only [hpj, flipFin2, ↓reduceIte] at h0 h1
      change (if leafFreeW (mapL L) (σ.pi i) 0 then 1 else 0) +
             (if leafFreeW (mapL L) (σ.pi i) 1 then 1 else 0) = _
      have h0' : leafFreeW (mapL L) (σ.pi i) 1 = leafFreeW L i 0 := h0
      have h1' : leafFreeW (mapL L) (σ.pi i) 0 = leafFreeW L i 1 := h1
      rw [h0', h1', add_comm]
  have huncov : ∀ L (l : Fin 12),
      leafUncovered F' E' (mapL L) (σ.applyLeaf l) = leafUncovered F E L l := by
    intro L l
    unfold leafUncovered
    congr 1
    · dsimp [F']; rw [σ.symm_apply_apply]
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      dsimp [E', mapL]
      constructor
      · intro h l'
        have := h (σ.applyLeaf l')
        rwa [σ.symm_apply_apply, σ.symm_apply_apply] at this
      · intro h l'
        have := h (σ.symm.applyLeaf l')
        rwa [σ.symm_apply_apply]
  have huncovW : ∀ L (i : Fin 3) (j : Fin 2),
      leafUncovW F' E' (mapL L) (σ.pi i) (flipFin2 (σ.pj i) j) = leafUncovW F E L i j := by
    intro L i j
    unfold leafUncovW
    cases hpk : σ.pk i j
    · have h0 : leafIdx (σ.pi i) (flipFin2 (σ.pj i) j) 0 = σ.applyLeaf (leafIdx i j 0) := by
        simp [Tree3Aut.applyLeaf_idx, flipFin2, hpk]
      have h1 : leafIdx (σ.pi i) (flipFin2 (σ.pj i) j) 1 = σ.applyLeaf (leafIdx i j 1) := by
        simp [Tree3Aut.applyLeaf_idx, flipFin2, hpk]
      rw [h0, h1, huncov, huncov]
    · have h0 : leafIdx (σ.pi i) (flipFin2 (σ.pj i) j) 0 = σ.applyLeaf (leafIdx i j 1) := by
        simp [Tree3Aut.applyLeaf_idx, flipFin2, hpk]
      have h1 : leafIdx (σ.pi i) (flipFin2 (σ.pj i) j) 1 = σ.applyLeaf (leafIdx i j 0) := by
        simp [Tree3Aut.applyLeaf_idx, flipFin2, hpk]
      rw [h0, h1, huncov, huncov, add_comm]
  have hsideB : ∀ L (i : Fin 3), leafSideB F' E' (mapL L) (σ.pi i) = leafSideB F E L i := by
    intro L i
    unfold leafSideB
    cases hpj : σ.pj i
    · have h0 := huncovW L i 0; have h1 := huncovW L i 1
      simp only [hpj, flipFin2, Bool.false_eq_true, ↓reduceIte] at h0 h1
      rw [h0, h1]
    · have h0 := huncovW L i 0; have h1 := huncovW L i 1
      simp only [hpj, flipFin2, ↓reduceIte] at h0 h1
      have h0' : leafUncovW F' E' (mapL L) (σ.pi i) 1 = leafUncovW F E L i 0 := h0
      have h1' : leafUncovW F' E' (mapL L) (σ.pi i) 0 = leafUncovW F E L i 1 := h1
      rw [h0', h1', pairCode_comm]
  have hsideA : ∀ L (i : Fin 3), leafSideA (mapL L) (σ.pi i) = leafSideA L i := by
    intro L i
    -- Enumerate all 6 permutations of `Fin 3`: `σ.pi` maps the other two branches `{a, b}` of `i`
    -- bijectively to the other two branches of `σ.pi i`!
    have hother : ∀ a b : Fin 3, a ≠ i → b ≠ i → a ≠ b →
        leafSideA (mapL L) (σ.pi i) = pairCode (leafBranchM (mapL L) (σ.pi a)) (leafBranchM (mapL L) (σ.pi b)) := by
      intro a b hai hbi hab
      have h1 : σ.pi a ≠ σ.pi i := fun h => hai (σ.pi.injective h)
      have h2 : σ.pi b ≠ σ.pi i := fun h => hbi (σ.pi.injective h)
      have h3 : σ.pi a ≠ σ.pi b := fun h => hab (σ.pi.injective h)
      generalize hp1 : σ.pi i = x at h1 h2 ⊢
      generalize hp2 : σ.pi a = y at h1 h3 ⊢
      generalize hp3 : σ.pi b = z at h2 h3 ⊢
      fin_cases x <;> fin_cases y <;> fin_cases z <;>
        first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact absurd rfl h3
        | (dsimp [leafSideA]; try exact pairCode_comm _ _)
    fin_cases i
    · rw [hother 1 2 (by decide) (by decide) (by decide), hbranchM, hbranchM]; rfl
    · rw [hother 0 2 (by decide) (by decide) (by decide), hbranchM, hbranchM]; rfl
    · rw [hother 0 1 (by decide) (by decide) (by decide), hbranchM, hbranchM]; rfl
  have hdiff : ∀ L (j : Fin 15), leafEdgeDiff F' E' (mapL L) j = leafEdgeDiff F E L j := by
    intro L j
    unfold leafEdgeDiff
    rw [← Equiv.sum_comp σ.pi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsideA, hsideB]
  have hcard : ∀ L, leafCard (mapL L) = leafCard L := by
    intro L
    unfold leafCard
    refine Finset.card_bij (fun l _ => σ.symm.applyLeaf l) ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_filter] at hl ⊢; exact ⟨Finset.mem_univ _, hl.2⟩
    · intro l1 _ l2 _ h; exact σ.leafEquiv.symm.injective h
    · intro l hl
      rw [Finset.mem_filter] at hl
      refine ⟨σ.applyLeaf l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply l⟩
      dsimp [mapL]; rw [σ.symm_apply_apply]; exact hl.2
  have hinter : ∀ L,
      polyEvalInt (d3InteriorI (leafBranchM (mapL L) 0) (leafBranchM (mapL L) 1) (leafBranchM (mapL L) 2)) t =
      polyEvalInt (d3InteriorI (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t ∧
      polyEvalInt (d3InteriorIv (leafBranchM (mapL L) 0) (leafBranchM (mapL L) 1) (leafBranchM (mapL L) 2)) t =
      polyEvalInt (d3InteriorIv (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t := by
    intro L
    have hsumM :
        leafBranchM (mapL L) 0 + leafBranchM (mapL L) 1 + leafBranchM (mapL L) 2 =
        leafBranchM L 0 + leafBranchM L 1 + leafBranchM L 2 := by
      have h1 : ∑ i : Fin 3, leafBranchM (mapL L) i = ∑ i : Fin 3, leafBranchM L i := by
        rw [← Equiv.sum_comp σ.pi]
        exact Finset.sum_congr rfl fun i _ => hbranchM L i
      simpa [Fin.sum_univ_three, add_assoc] using h1
    have hprodM :
        ((1 + t) ^ leafBranchM (mapL L) 0 + t) *
        ((1 + t) ^ leafBranchM (mapL L) 1 + t) *
        ((1 + t) ^ leafBranchM (mapL L) 2 + t) =
        ((1 + t) ^ leafBranchM L 0 + t) *
        ((1 + t) ^ leafBranchM L 1 + t) *
        ((1 + t) ^ leafBranchM L 2 + t) := by
      have h1 : ∏ i : Fin 3, ((1 + t) ^ leafBranchM (mapL L) i + t) =
                ∏ i : Fin 3, ((1 + t) ^ leafBranchM L i + t) := by
        rw [← Equiv.prod_comp σ.pi]
        exact Finset.prod_congr rfl fun i _ => by rw [hbranchM L i]
      simpa [Fin.prod_univ_three, mul_assoc] using h1
    rw [polyEvalInt_d3InteriorI, polyEvalInt_d3InteriorI,
        polyEvalInt_d3InteriorIv, polyEvalInt_d3InteriorIv, hsumM, hprodM]
    exact ⟨rfl, rfl⟩
  unfold configSlackReal
  symm
  refine Finset.sum_nbij' mapL invL ?_ ?_ ?_ ?_ ?_
  · intro L hL
    rw [Finset.mem_filter] at hL ⊢
    exact ⟨Finset.mem_univ _, (hvalid L).mpr hL.2⟩
  · intro L' hL'
    rw [Finset.mem_filter] at hL' ⊢
    refine ⟨Finset.mem_univ _, (hvalid (invL L')).mp ?_⟩
    have heq : mapL (invL L') = L' := by ext l; dsimp [mapL, invL]; rw [σ.apply_symm_apply]
    rw [heq]; exact hL'.2
  · intro L _; ext l; dsimp [mapL, invL]; rw [σ.symm_apply_apply]
  · intro L' _; ext l; dsimp [mapL, invL]; rw [σ.apply_symm_apply]
  · intro L _
    rcases hinter L with ⟨hI, hIv⟩
    dsimp only
    have hsum_diff :
        (∑ j : Fin 15, nu j * leafEdgeDiff F' E' (mapL L) j) =
        ∑ j : Fin 15, nu j * leafEdgeDiff F E L j :=
      Finset.sum_congr rfl fun j _ => by rw [hdiff L j]
    rw [hcard, hI, hIv, hsum_diff]

/-! ### Bitmask representation of `(F, E)` on `Fin 12` and 48 cross-branch pairs -/

/-- The 48 ordered cross-branch pairs `(a, b)` with `a < b` and `a / 4 ≠ b / 4`,
matching `CROSS_PAIRS` in `gen_g7_cert.py`. -/
def crossPairs : Array (Fin 12 × Fin 12) :=
  ((List.finRange 12).flatMap fun a =>
    (List.finRange 12).filterMap fun b =>
      if a.val < b.val && a.val / 4 != b.val / 4 then some (a, b) else none).toArray

theorem crossPairs_size : crossPairs.size = 48 := by decide

def FOfMask (Fmask : ℕ) : Fin 12 → Bool :=
  fun l => ((Fmask >>> l.val) &&& 1) == 1

def maskOfF (F : Fin 12 → Bool) : ℕ :=
  (List.finRange 12).foldl (fun acc l => if F l then acc ||| (1 <<< l.val) else acc) 0

def EOfMask (Emask : ℕ) : Fin 12 → Fin 12 → Bool :=
  fun l1 l2 =>
    (List.range 48).any fun idx =>
      (((Emask >>> idx) &&& 1) == 1) &&
      let p := crossPairs[idx]!
      (p.1 == l1 && p.2 == l2) || (p.1 == l2 && p.2 == l1)

def maskOfE (E : Fin 12 → Fin 12 → Bool) : ℕ :=
  (List.range 48).foldl (fun acc idx =>
    let p := crossPairs[idx]!
    if E p.1 p.2 then acc ||| (1 <<< idx) else acc) 0

/-- Admissibility predicate on a Boolean leaf relation `E`, with the last of the five constraints
split into two cases below,
matching `is_admissible_mask` in `gen_g7_cert.py`:
0. every leaf has `E`-degree `≤ 2`,
1. no 2-edge path `a - b - c` with `a / 4 = c / 4`,
2. no disjoint edges `(a1, b1), (a2, b2)` with sibling endpoints (`a1/2 = a2/2 ∧ b1/2 = b2/2`),
3. no pure `E`-cycle of length 3, 4, 5, or 6,
4. no simple 3-edge `E`-path with sibling endpoints (`a/2 = d/2`),
5. no simple 4-edge `E`-path with sibling endpoints (`a/2 = e/2`). -/
def isAdmissibleEdgeGraph (E : Fin 12 → Fin 12 → Bool) : Prop :=
  (∀ l, (Finset.univ.filter (fun l' : Fin 12 => E l l' = true)).card ≤ 2) ∧
  (∀ a b c : Fin 12, E a b = true → E b c = true → a ≠ c → a.val / 4 ≠ c.val / 4) ∧
  (∀ a1 b1 a2 b2 : Fin 12, E a1 b1 = true → E a2 b2 = true →
    a1 ≠ a2 → a1 ≠ b2 → b1 ≠ a2 → b1 ≠ b2 →
    ¬ (a1.val / 2 = a2.val / 2 ∧ b1.val / 2 = b2.val / 2)) ∧
  (∀ v0 v1 v2 : Fin 12, E v0 v1 = true → E v1 v2 = true → E v2 v0 = true → False) ∧
  (∀ v0 v1 v2 v3 : Fin 12,
    E v0 v1 = true → E v1 v2 = true → E v2 v3 = true →
    ([v0, v1, v2, v3] : List (Fin 12)).Nodup →
    E v3 v0 = false ∧ v0.val / 2 ≠ v3.val / 2) ∧
  (∀ v0 v1 v2 v3 v4 : Fin 12,
    E v0 v1 = true → E v1 v2 = true → E v2 v3 = true → E v3 v4 = true →
    ([v0, v1, v2, v3, v4] : List (Fin 12)).Nodup →
    E v4 v0 = false ∧ v0.val / 2 ≠ v4.val / 2) ∧
  (∀ v0 v1 v2 v3 v4 v5 : Fin 12,
    E v0 v1 = true → E v1 v2 = true → E v2 v3 = true → E v3 v4 = true → E v4 v5 = true →
    ([v0, v1, v2, v3, v4, v5] : List (Fin 12)).Nodup →
    E v5 v0 = false)

/-- Monotonicity: removing edges preserves `isAdmissibleEdgeGraph`! -/
theorem isAdmissibleEdgeGraph_mono {E1 E2 : Fin 12 → Fin 12 → Bool}
    (hsub : ∀ a b, E1 a b = true → E2 a b = true) (h2 : isAdmissibleEdgeGraph E2) :
    isAdmissibleEdgeGraph E1 := by
  rcases h2 with ⟨hdeg, h2p, hdisj, hc3, hc4, hc5, hc6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    refine le_trans (Finset.card_le_card fun l' hl' => ?_) (hdeg l)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl' ⊢
    exact hsub l l' hl'
  · intro a b c h1 h2' hne; exact h2p a b c (hsub _ _ h1) (hsub _ _ h2') hne
  · intro a1 b1 a2 b2 h1 h2' h3 h4 h5 h6; exact hdisj a1 b1 a2 b2 (hsub _ _ h1) (hsub _ _ h2') h3 h4 h5 h6
  · intro v0 v1 v2 h01 h12 h20; exact hc3 v0 v1 v2 (hsub _ _ h01) (hsub _ _ h12) (hsub _ _ h20)
  · intro v0 v1 v2 v3 h01 h12 h23 hnd
    have h := hc4 v0 v1 v2 v3 (hsub _ _ h01) (hsub _ _ h12) (hsub _ _ h23) hnd
    refine ⟨?_, h.2⟩
    cases he : E1 v3 v0 with
    | false => rfl
    | true => exact absurd (hsub _ _ he) (by simp [h.1])
  · intro v0 v1 v2 v3 v4 h01 h12 h23 h34 hnd
    have h := hc5 v0 v1 v2 v3 v4 (hsub _ _ h01) (hsub _ _ h12) (hsub _ _ h23) (hsub _ _ h34) hnd
    refine ⟨?_, h.2⟩
    cases he : E1 v4 v0 with
    | false => rfl
    | true => exact absurd (hsub _ _ he) (by simp [h.1])
  · intro v0 v1 v2 v3 v4 v5 h01 h12 h23 h34 h45 hnd
    have h := hc6 v0 v1 v2 v3 v4 v5 (hsub _ _ h01) (hsub _ _ h12) (hsub _ _ h23) (hsub _ _ h34) (hsub _ _ h45) hnd
    cases he : E1 v5 v0 with
    | false => rfl
    | true => exact absurd (hsub _ _ he) (by simp [h])

/-- Every real depth-3 ball in a cubic graph of girth `≥ 7` induces an admissible leaf-edge graph! -/
theorem ballLeafE_admissible {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (hg : (7 : ℕ∞) ≤ G.egirth)
    (v : Fin n) (B : Depth3Ball G v) (J : Finset (Fin n)) :
    isAdmissibleEdgeGraph (ballLeafE G B J) := by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg6 : (6 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hE_adj : ∀ a b : Fin 12, ballLeafE G B J a b = true → G.Adj (B.leaf a) (B.leaf b) := by
    intro a b h
    simp only [ballLeafE, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have hleaf_w : ∀ l : Fin 12, G.Adj (B.w (leafBranch l) (leafSub l)) (B.leaf l) :=
    fun l => B.adj_w_x (leafBranch l) (leafSub l) (leafBit l)
  have hsame_w : ∀ a b : Fin 12, a.val / 2 = b.val / 2 →
      leafBranch a = leafBranch b ∧ leafSub a = leafSub b := by
    intro a b h; constructor <;> (ext; dsimp [leafBranch, leafSub]; omega)
  have hsame_u : ∀ a b : Fin 12, a.val / 4 = b.val / 4 → leafBranch a = leafBranch b := by
    intro a b h; ext; dsimp [leafBranch]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (0) degree <= 2: `B.w` is a neighbor of `B.leaf l` outside `image B.leaf`
    intro l
    have hcard_nb : (G.neighborFinset (B.leaf l)).card = 3 := by
      rw [G.card_neighborFinset_eq_degree]; exact hc (B.leaf l)
    have hw_in : B.w (leafBranch l) (leafSub l) ∈ G.neighborFinset (B.leaf l) :=
      (G.mem_neighborFinset _ _).mpr (hleaf_w l).symm
    have hsub : (Finset.univ.filter (fun l' : Fin 12 => ballLeafE G B J l l' = true)).image B.leaf ⊆
        (G.neighborFinset (B.leaf l)).erase (B.w (leafBranch l) (leafSub l)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨l', hl', rfl⟩
      rw [Finset.mem_filter] at hl'
      rw [Finset.mem_erase, G.mem_neighborFinset]
      exact ⟨B.x_ne_w _ _ _ _ _, hE_adj l l' hl'.2⟩
    calc
      (Finset.univ.filter (fun l' : Fin 12 => ballLeafE G B J l l' = true)).card
          = ((Finset.univ.filter (fun l' : Fin 12 => ballLeafE G B J l l' = true)).image B.leaf).card :=
        (Finset.card_image_of_injective _ B.leaf_inj).symm
      _ ≤ ((G.neighborFinset (B.leaf l)).erase (B.w (leafBranch l) (leafSub l))).card :=
        Finset.card_le_card hsub
      _ = 2 := by rw [Finset.card_erase_of_mem hw_in, hcard_nb]
  · -- (1) No 2-edge path `a - b - c` with `a / 4 = c / 4`
    intro a b c hab hbc hac hbr
    have hab' := hE_adj a b hab
    have hbc' := hE_adj b c hbc
    have hbu := hsame_u a c hbr
    by_cases hsub : a.val / 2 = c.val / 2
    · -- 4-cycle `w - a - b - c - w`
      rcases hsame_w a c hsub with ⟨hi, hj⟩
      have hwa : G.Adj (B.w (leafBranch a) (leafSub a)) (B.leaf a) := hleaf_w a
      have hwc : G.Adj (B.w (leafBranch a) (leafSub a)) (B.leaf c) := by rw [hi, hj]; exact hleaf_w c
      exact no_cycle4 hg5 hwa hab' hbc' hwc.symm
        (B.x_ne_w _ _ _ _ _).symm (fun h => hac (B.leaf_inj h))
    · -- 6-cycle `u - w_a - a - b - c - w_c - u`
      have hsub_ne : leafSub a ≠ leafSub c := by
        intro h; apply hsub
        have h1 : a.val / 4 = c.val / 4 := hbr
        have h2 : (a.val % 4) / 2 = (c.val % 4) / 2 := congrArg Fin.val h
        omega
      have hnd : ([B.u (leafBranch a), B.w (leafBranch a) (leafSub a), B.leaf a,
                   B.leaf b, B.leaf c, B.w (leafBranch a) (leafSub c)] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨(B.w_ne_u _ _ _).symm, (B.x_ne_u _ _ _ _).symm, (B.x_ne_u _ _ _ _).symm,
            (B.x_ne_u _ _ _ _).symm, (B.w_ne_u _ _ _).symm⟩,
          ⟨(B.x_ne_w _ _ _ _ _).symm, (B.x_ne_w _ _ _ _ _).symm, (B.x_ne_w _ _ _ _ _).symm,
            fun h => hsub_ne (B.w_inj _ h)⟩,
          ⟨G.ne_of_adj hab', fun h => hac (B.leaf_inj h), B.x_ne_w _ _ _ _ _⟩,
          ⟨G.ne_of_adj hbc', B.x_ne_w _ _ _ _ _⟩,
          B.x_ne_w _ _ _ _ _⟩
      have hwc : G.Adj (B.w (leafBranch a) (leafSub c)) (B.leaf c) := by rw [hbu]; exact hleaf_w c
      exact no_cycle6 hg (B.adj_u_w _ _) (hleaf_w a) hab' hbc' hwc.symm (B.adj_u_w _ _).symm hnd
  · -- (2) No two disjoint edges `(a1, b1), (a2, b2)` with sibling endpoints
    intro a1 b1 a2 b2 h1 h2 hne1 hne2 hne3 hne4 ⟨hsA, hsB⟩
    have h1' := hE_adj a1 b1 h1
    have h2' := hE_adj a2 b2 h2
    rcases hsame_w a1 a2 hsA with ⟨hiA, hjA⟩
    rcases hsame_w b1 b2 hsB with ⟨hiB, hjB⟩
    have hbranch_ne : leafBranch a1 ≠ leafBranch b1 := by
      intro hEq
      exact B.not_adj_xx_same_branch (leafBranch a1) (leafSub a1) (leafBit a1)
        (leafSub b1) (leafBit b1) (by dsimp [Depth3Ball.leaf] at h1'; rw [← hEq] at h1'; exact h1')
    have hwa2 : G.Adj (B.w (leafBranch a1) (leafSub a1)) (B.leaf a2) := by
      rw [hiA, hjA]; exact hleaf_w a2
    have hwb2 : G.Adj (B.w (leafBranch b1) (leafSub b1)) (B.leaf b2) := by
      rw [hiB, hjB]; exact hleaf_w b2
    have hnd : ([B.w (leafBranch a1) (leafSub a1), B.leaf a1, B.leaf b1,
                 B.w (leafBranch b1) (leafSub b1), B.leaf b2, B.leaf a2] : List (Fin n)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨(B.x_ne_w _ _ _ _ _).symm, (B.x_ne_w _ _ _ _ _).symm,
          fun h => hbranch_ne (B.w_disj _ _ _ _ h).1,
          (B.x_ne_w _ _ _ _ _).symm, (B.x_ne_w _ _ _ _ _).symm⟩,
        ⟨G.ne_of_adj h1', B.x_ne_w _ _ _ _ _, fun h => hne2 (B.leaf_inj h), fun h => hne1 (B.leaf_inj h)⟩,
        ⟨B.x_ne_w _ _ _ _ _, fun h => hne4 (B.leaf_inj h), fun h => hne3 (B.leaf_inj h)⟩,
        ⟨(B.x_ne_w _ _ _ _ _).symm, (B.x_ne_w _ _ _ _ _).symm⟩,
        G.ne_of_adj h2'.symm⟩
    exact no_cycle6 hg (hleaf_w a1) h1' (hleaf_w b1).symm hwb2 h2'.symm hwa2.symm hnd
  · -- (3) No 3-cycle in E
    intro v0 v1 v2 h01 h12 h20
    exact no_cycle3 hg4 (hE_adj _ _ h01) (hE_adj _ _ h12) (hE_adj _ _ h20)
  · -- (4) No 4-cycle in E and no 3-edge path with sibling endpoints
    intro v0 v1 v2 v3 h01 h12 h23 hnd
    have hnd' := hnd.map B.leaf_inj
    constructor
    · cases h30 : ballLeafE G B J v3 v0 with
      | false => rfl
      | true =>
        exfalso
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hnd'
        exact no_cycle4 hg5 (hE_adj _ _ h01) (hE_adj _ _ h12) (hE_adj _ _ h23) (hE_adj _ _ h30)
          hnd'.1.2.1 hnd'.2.1.2
    · intro hsib
      rcases hsame_w v0 v3 hsib with ⟨hi, hj⟩
      have hw3 : G.Adj (B.w (leafBranch v0) (leafSub v0)) (B.leaf v3) := by
        rw [hi, hj]; exact hleaf_w v3
      have hnd5 : ([B.w (leafBranch v0) (leafSub v0), B.leaf v0, B.leaf v1,
                    B.leaf v2, B.leaf v3] : List (Fin n)).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, by simpa using hnd'⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(B.x_ne_w _ _ _ _ _).symm, (B.x_ne_w _ _ _ _ _).symm,
               (B.x_ne_w _ _ _ _ _).symm, (B.x_ne_w _ _ _ _ _).symm⟩
      exact no_cycle5 hg6 (hleaf_w v0) (hE_adj _ _ h01) (hE_adj _ _ h12) (hE_adj _ _ h23) hw3.symm hnd5
  · -- (5) No 5-cycle in E and no 4-edge path with sibling endpoints
    intro v0 v1 v2 v3 v4 h01 h12 h23 h34 hnd
    have hnd' := hnd.map B.leaf_inj
    constructor
    · cases h40 : ballLeafE G B J v4 v0 with
      | false => rfl
      | true =>
        exfalso
        exact no_cycle5 hg6 (hE_adj _ _ h01) (hE_adj _ _ h12) (hE_adj _ _ h23) (hE_adj _ _ h34)
          (hE_adj _ _ h40) (by simpa using hnd')
    · intro hsib
      rcases hsame_w v0 v4 hsib with ⟨hi, hj⟩
      have hw4 : G.Adj (B.w (leafBranch v0) (leafSub v0)) (B.leaf v4) := by
        rw [hi, hj]; exact hleaf_w v4
      have hnd6 : ([B.w (leafBranch v0) (leafSub v0), B.leaf v0, B.leaf v1,
                    B.leaf v2, B.leaf v3, B.leaf v4] : List (Fin n)).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, by simpa using hnd'⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(B.x_ne_w _ _ _ _ _).symm, (B.x_ne_w _ _ _ _ _).symm,
               (B.x_ne_w _ _ _ _ _).symm, (B.x_ne_w _ _ _ _ _).symm, (B.x_ne_w _ _ _ _ _).symm⟩
      exact no_cycle6 hg (hleaf_w v0) (hE_adj _ _ h01) (hE_adj _ _ h12) (hE_adj _ _ h23)
        (hE_adj _ _ h34) hw4.symm hnd6
  · -- (6) No 6-cycle in E
    intro v0 v1 v2 v3 v4 v5 h01 h12 h23 h34 h45 hnd
    have hnd' := hnd.map B.leaf_inj
    cases h50 : ballLeafE G B J v5 v0 with
    | false => rfl
    | true =>
      exfalso
      exact no_cycle6 hg (hE_adj _ _ h01) (hE_adj _ _ h12) (hE_adj _ _ h23) (hE_adj _ _ h34)
        (hE_adj _ _ h45) (hE_adj _ _ h50) (by simpa using hnd')

end CubicGirth
