module

public import CubicGirth.Girth7Ind00
public import CubicGirth.Girth7Ind01
public import CubicGirth.Girth7Ind02
public import CubicGirth.Girth7Ind03
public import CubicGirth.Girth7Ind04
public import CubicGirth.Girth7Ind05
public import CubicGirth.Girth7Ind06
public import CubicGirth.Girth7Ind07
public import CubicGirth.Girth7Ind08
public import CubicGirth.Girth7Ind09
public import CubicGirth.Girth7Ind10
public import CubicGirth.Girth7Ind11
public import CubicGirth.Girth7Ind12
public import CubicGirth.Girth7Ind13
public import CubicGirth.Girth7Ind14
public import CubicGirth.Girth7Ind15

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Complete girth-7 `(F, E)` orbit induction (`5,195` tabulated representatives)

Combines the 16 parallel extension-and-refutation shards `Girth7Ind00..15` with `Girth7Canon`
to prove by induction on `|E|` that every admissible depth-3 leaf configuration `(F, E)`
with `E ⊆ F × F` lies in the `Aut(T_3)`-orbit of one of the 5,195 canonical pairs in `canonTree`.
-/

/-- Every canonical orbit `r < 5195` passes `checkOrbitExt` via one of the 16 verified shards. -/
theorem all_orbits_ext_ok (r : ℕ) (hr : r < 5195) :
    ∃ acts : List ℕ, checkOrbitExt (canonTree.get r).1 (canonTree.get r).2 acts = true := by
  by_cases h0  : r < 529
  · exact checkExtSlice_get 0 g7IndData00 g7IndShard00_ok r (by omega) (by rw [g7IndData00_len]; omega)
  by_cases h1  : r < 1016
  · exact checkExtSlice_get 529 g7IndData01 g7IndShard01_ok r (by omega) (by rw [g7IndData01_len]; omega)
  by_cases h2  : r < 1361
  · exact checkExtSlice_get 1016 g7IndData02 g7IndShard02_ok r (by omega) (by rw [g7IndData02_len]; omega)
  by_cases h3  : r < 1800
  · exact checkExtSlice_get 1361 g7IndData03 g7IndShard03_ok r (by omega) (by rw [g7IndData03_len]; omega)
  by_cases h4  : r < 2123
  · exact checkExtSlice_get 1800 g7IndData04 g7IndShard04_ok r (by omega) (by rw [g7IndData04_len]; omega)
  by_cases h5  : r < 2364
  · exact checkExtSlice_get 2123 g7IndData05 g7IndShard05_ok r (by omega) (by rw [g7IndData05_len]; omega)
  by_cases h6  : r < 2773
  · exact checkExtSlice_get 2364 g7IndData06 g7IndShard06_ok r (by omega) (by rw [g7IndData06_len]; omega)
  by_cases h7  : r < 3106
  · exact checkExtSlice_get 2773 g7IndData07 g7IndShard07_ok r (by omega) (by rw [g7IndData07_len]; omega)
  by_cases h8  : r < 3373
  · exact checkExtSlice_get 3106 g7IndData08 g7IndShard08_ok r (by omega) (by rw [g7IndData08_len]; omega)
  by_cases h9  : r < 3598
  · exact checkExtSlice_get 3373 g7IndData09 g7IndShard09_ok r (by omega) (by rw [g7IndData09_len]; omega)
  by_cases h10 : r < 3957
  · exact checkExtSlice_get 3598 g7IndData10 g7IndShard10_ok r (by omega) (by rw [g7IndData10_len]; omega)
  by_cases h11 : r < 4232
  · exact checkExtSlice_get 3957 g7IndData11 g7IndShard11_ok r (by omega) (by rw [g7IndData11_len]; omega)
  by_cases h12 : r < 4471
  · exact checkExtSlice_get 4232 g7IndData12 g7IndShard12_ok r (by omega) (by rw [g7IndData12_len]; omega)
  by_cases h13 : r < 4728
  · exact checkExtSlice_get 4471 g7IndData13 g7IndShard13_ok r (by omega) (by rw [g7IndData13_len]; omega)
  by_cases h14 : r < 4969
  · exact checkExtSlice_get 4728 g7IndData14 g7IndShard14_ok r (by omega) (by rw [g7IndData14_len]; omega)
  exact checkExtSlice_get 4969 g7IndData15 g7IndShard15_ok r (by omega) (by rw [g7IndData15_len]; omega)

private theorem testBit_one_shiftLeft (e k : ℕ) :
    (1 <<< e).testBit k = decide (e = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : e = k
  · subst h; simp
  · simp only [h, decide_false]
    by_cases hle : e ≤ k
    · simp only [hle, decide_true, Bool.true_and]
      have hpos : 0 < k - e := by omega
      have hsr : 1 >>> (k - e) = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (by
          have : 2 ≤ 2 ^ (k - e) := Nat.le_self_pow (by omega) 2
          omega)
      rw [Nat.testBit, hsr]
      decide
    · simp [hle]

private theorem testBit_eq_zero_iff (n k : ℕ) :
    ((n >>> k) &&& 1) = 0 ↔ n.testBit k = false := by
  rw [Nat.testBit, Nat.and_one_is_mod, Nat.and_comm 1 (n >>> k), Nat.and_one_is_mod]
  rcases (by omega : (n >>> k) % 2 = 0 ∨ (n >>> k) % 2 = 1) with h | h <;> simp [h]

private theorem testBit_eq_one_iff (n k : ℕ) :
    ((n >>> k) &&& 1) = 1 ↔ n.testBit k = true := by
  rw [Nat.testBit, Nat.and_one_is_mod, Nat.and_comm 1 (n >>> k), Nat.and_one_is_mod]
  rcases (by omega : (n >>> k) % 2 = 0 ∨ (n >>> k) % 2 = 1) with h | h <;> simp [h]

private theorem Tree3Aut.comp_symm_applyLeaf (σ2 σ1 : Tree3Aut) (l : Fin 12) :
    (σ2.comp σ1).symm.applyLeaf l = σ1.symm.applyLeaf (σ2.symm.applyLeaf l) := by
  apply (σ2.comp σ1).leafEquiv.injective
  change (σ2.comp σ1).applyLeaf ((σ2.comp σ1).symm.applyLeaf l) =
    (σ2.comp σ1).applyLeaf (σ1.symm.applyLeaf (σ2.symm.applyLeaf l))
  rw [(σ2.comp σ1).apply_symm_apply, Tree3Aut.comp_applyLeaf, σ1.apply_symm_apply, σ2.apply_symm_apply]

private def edgeCount48 (Emask : ℕ) : ℕ :=
  ((Finset.range 48).filter (fun idx => Emask.testBit idx = true)).card

private theorem EOfMask_eq_iff_testBit (Emask : ℕ) (l1 l2 : Fin 12) :
    EOfMask Emask l1 l2 = true ↔
      l1.val / 4 ≠ l2.val / 4 ∧ Emask.testBit (crossPairIdx l1.val l2.val) = true := by
  rw [← eBitSet_eq_EOfMask]
  unfold eBitSet
  rw [Bool.and_eq_true, decide_eq_true_eq, crossPairIdx_lt_48_iff, beq_iff_eq, testBit_eq_one_iff]

private theorem EOfMask_zero (l1 l2 : Fin 12) : EOfMask 0 l1 l2 = false := by
  cases h : EOfMask 0 l1 l2 with
  | false => rfl
  | true =>
    have := (EOfMask_eq_iff_testBit 0 l1 l2).mp h
    simp at this

/-- Every admissible `(Fmask, Emask)` with `Fmask < 4096` and all edge endpoints in `Fmask`
lies in the `Aut(T_3)`-orbit of some canonical pair `canonTree.get r` (`r < 5195`). -/
theorem exists_canon_orbit_of_admissible (Fmask Emask : ℕ) (hF : Fmask < 4096)
    (hend : ∀ idx : ℕ, Emask.testBit idx = true →
      idx < 48 ∧ Fmask.testBit (crossPairOfIdx idx).1 = true ∧
      Fmask.testBit (crossPairOfIdx idx).2 = true)
    (hadm : isAdmissibleEdgeGraph (EOfMask Emask)) :
    ∃ r < 5195, ∃ σ : Tree3Aut,
      (∀ l : Fin 12, FOfMask (canonTree.get r).1 l = FOfMask Fmask (σ.symm.applyLeaf l)) ∧
      (∀ l1 l2 : Fin 12,
        EOfMask (canonTree.get r).2 l1 l2 = EOfMask Emask (σ.symm.applyLeaf l1) (σ.symm.applyLeaf l2)) := by
  suffices hmain : ∀ k : ℕ, ∀ E : ℕ, edgeCount48 E = k →
      (∀ idx : ℕ, E.testBit idx = true →
        idx < 48 ∧ Fmask.testBit (crossPairOfIdx idx).1 = true ∧
        Fmask.testBit (crossPairOfIdx idx).2 = true) →
      isAdmissibleEdgeGraph (EOfMask E) →
      ∃ r < 5195, ∃ σ : Tree3Aut,
        (∀ l : Fin 12, FOfMask (canonTree.get r).1 l = FOfMask Fmask (σ.symm.applyLeaf l)) ∧
        (∀ l1 l2 : Fin 12,
          EOfMask (canonTree.get r).2 l1 l2 = EOfMask E (σ.symm.applyLeaf l1) (σ.symm.applyLeaf l2)) by
    exact hmain (edgeCount48 Emask) Emask rfl hend hadm
  intro k
  induction k with
  | zero =>
    intro E hcnt _ _
    rcases exists_canon_base Fmask hF with ⟨r, hr, code, hFr, hEr⟩
    refine ⟨r, hr, autOfNat code, ?_, ?_⟩
    · intro l; rw [← hFr, FOfMask_applyPermF]
    · intro l1 l2
      rw [hEr, EOfMask_zero]
      symm
      cases he : EOfMask E ((autOfNat code).symm.applyLeaf l1) ((autOfNat code).symm.applyLeaf l2) with
      | false => rfl
      | true =>
        exfalso
        have ⟨hbr, hbit⟩ := (EOfMask_eq_iff_testBit E _ _).mp he
        have hlt : crossPairIdx _ _ < 48 := (crossPairIdx_lt_48_iff _ _).mpr hbr
        have hmem : crossPairIdx ((autOfNat code).symm.applyLeaf l1).val
            ((autOfNat code).symm.applyLeaf l2).val ∈
            (Finset.range 48).filter (fun idx => E.testBit idx = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hbit⟩
        have hpos : 0 < edgeCount48 E := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
  | succ k ih =>
    intro E hcnt hEend hEadm
    have hpos : 0 < ((Finset.range 48).filter (fun idx => E.testBit idx = true)).card := by
      unfold edgeCount48 at hcnt; omega
    rcases Finset.card_pos.mp hpos with ⟨e0, he0_mem⟩
    rw [Finset.mem_filter, Finset.mem_range] at he0_mem
    rcases he0_mem with ⟨he0_lt, he0_bit⟩
    let E' : ℕ := E ^^^ (1 <<< e0)
    have hE'_bit : ∀ idx : ℕ, E'.testBit idx = if idx = e0 then false else E.testBit idx := by
      intro idx
      dsimp [E']
      rw [Nat.testBit_xor, testBit_one_shiftLeft]
      by_cases h : idx = e0
      · subst h; simp [he0_bit]
      · have h' : e0 ≠ idx := Ne.symm h
        simp [h, h']
    have hE'_sub : ∀ a b : Fin 12, EOfMask E' a b = true → EOfMask E a b = true := by
      intro a b hab
      rw [EOfMask_eq_iff_testBit] at hab ⊢
      refine ⟨hab.1, ?_⟩
      rw [hE'_bit] at hab
      by_cases h : crossPairIdx a.val b.val = e0
      · simp [h] at hab
      · simpa [h] using hab.2
    have hE'_end : ∀ idx : ℕ, E'.testBit idx = true →
        idx < 48 ∧ Fmask.testBit (crossPairOfIdx idx).1 = true ∧
        Fmask.testBit (crossPairOfIdx idx).2 = true := by
      intro idx hbit
      rw [hE'_bit] at hbit
      by_cases h : idx = e0
      · simp [h] at hbit
      · simp [h] at hbit; exact hEend idx hbit
    have hE'_cnt : edgeCount48 E' = k := by
      unfold edgeCount48 at hcnt ⊢
      have herase :
          (Finset.range 48).filter (fun idx => E'.testBit idx = true) =
          ((Finset.range 48).filter (fun idx => E.testBit idx = true)).erase e0 := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hE'_bit]
        by_cases h : idx = e0 <;> simp [h]
      rw [herase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he0_lt, he0_bit⟩), hcnt]
      omega
    have hE'_adm : isAdmissibleEdgeGraph (EOfMask E') := isAdmissibleEdgeGraph_mono hE'_sub hEadm
    rcases ih E' hE'_cnt hE'_end hE'_adm with ⟨r1, hr1, σ1, hF1, hE1⟩
    let F1 := (canonTree.get r1).1
    let E1 := (canonTree.get r1).2
    have he0_lt' := crossPairOfIdx_lt ⟨e0, he0_lt⟩
    let a0 : Fin 12 := ⟨(crossPairOfIdx e0).1, he0_lt'.1⟩
    let b0 : Fin 12 := ⟨(crossPairOfIdx e0).2, he0_lt'.2.1⟩
    let a1 : Fin 12 := σ1.applyLeaf a0
    let b1 : Fin 12 := σ1.applyLeaf b0
    have hab1_br : a1.val / 4 ≠ b1.val / 4 := by
      dsimp [a1, b1]
      rw [σ1.same_branch_iff]
      exact he0_lt'.2.2.2
    let e1 : ℕ := crossPairIdx a1.val b1.val
    have he1_lt : e1 < 48 := (crossPairIdx_lt_48_iff a1 b1).mpr hab1_br
    -- `e1` is NOT set in `E1`
    have he1_not : ((E1 >>> e1) &&& 1) = 0 := by
      rw [testBit_eq_zero_iff]
      cases hbit : E1.testBit e1 with
      | false => rfl
      | true =>
        exfalso
        have h1 : EOfMask E1 a1 b1 = true := (EOfMask_eq_iff_testBit E1 a1 b1).mpr ⟨hab1_br, hbit⟩
        rw [hE1 a1 b1] at h1
        have ha1' : σ1.symm.applyLeaf a1 = a0 := σ1.symm_apply_apply a0
        have hb1' : σ1.symm.applyLeaf b1 = b0 := σ1.symm_apply_apply b0
        rw [ha1', hb1', EOfMask_eq_iff_testBit] at h1
        have hidx0 : crossPairIdx a0.val b0.val = e0 := crossPairIdx_ofIdx ⟨e0, he0_lt⟩
        rw [hidx0, hE'_bit] at h1
        simp at h1
    -- Endpoints of `e1` are set in `F1`
    have hfa0 : FOfMask Fmask a0 = true := by
      rw [FOfMask_eq_testBit]; exact (hEend e0 he0_bit).2.1
    have hfb0 : FOfMask Fmask b0 = true := by
      rw [FOfMask_eq_testBit]; exact (hEend e0 he0_bit).2.2
    have hfa1 : F1.testBit a1.val = true := by
      rw [← FOfMask_eq_testBit, hF1 a1, σ1.symm_apply_apply]; exact hfa0
    have hfb1 : F1.testBit b1.val = true := by
      rw [← FOfMask_eq_testBit, hF1 b1, σ1.symm_apply_apply]; exact hfb0
    have hpair1 := crossPairOfIdx_crossPairIdx a1 b1 hab1_br
    have he1_fa : ((F1 >>> (crossPairOfIdx e1).1) &&& 1) = 1 := by
      rw [testBit_eq_one_iff]; dsimp [e1]; rw [hpair1]
      by_cases hle : a1.val ≤ b1.val
      · rwa [min_eq_left hle]
      · rwa [min_eq_right (le_of_not_ge hle)]
    have he1_fb : ((F1 >>> (crossPairOfIdx e1).2) &&& 1) = 1 := by
      rw [testBit_eq_one_iff]; dsimp [e1]; rw [hpair1]
      by_cases hle : a1.val ≤ b1.val
      · rwa [max_eq_right hle]
      · rwa [max_eq_left (le_of_not_ge hle)]
    -- `EOfMask (E1 ||| (1 <<< e1))` equals `σ1`-pushforward of `EOfMask E`!
    have hE1_add_eq : ∀ l1 l2 : Fin 12,
        EOfMask (E1 ||| (1 <<< e1)) l1 l2 =
          EOfMask E (σ1.symm.applyLeaf l1) (σ1.symm.applyLeaf l2) := by
      intro l1 l2
      apply Bool.eq_iff_iff.mpr
      rw [EOfMask_eq_iff_testBit, EOfMask_eq_iff_testBit, Nat.testBit_or, Bool.or_eq_true,
          testBit_one_shiftLeft, decide_eq_true_eq]
      have hbr_iff : l1.val / 4 ≠ l2.val / 4 ↔
          (σ1.symm.applyLeaf l1).val / 4 ≠ (σ1.symm.applyLeaf l2).val / 4 := by
        rw [not_iff_not]; exact (σ1.symm.same_branch_iff l1 l2).symm
      have hidx_iff :
          (l1.val / 4 ≠ l2.val / 4 ∧ e1 = crossPairIdx l1.val l2.val) ↔
          ((σ1.symm.applyLeaf l1).val / 4 ≠ (σ1.symm.applyLeaf l2).val / 4 ∧
            crossPairIdx (σ1.symm.applyLeaf l1).val (σ1.symm.applyLeaf l2).val = e0) := by
        constructor
        · rintro ⟨hbr, heq⟩
          refine ⟨hbr_iff.mp hbr, ?_⟩
          have hp := congrArg crossPairOfIdx heq
          dsimp [e1] at hp
          rw [crossPairOfIdx_crossPairIdx a1 b1 hab1_br,
              crossPairOfIdx_crossPairIdx l1 l2 hbr] at hp
          rcases Prod.mk.inj hp with ⟨hmin, hmax⟩
          have hset : (l1 = a1 ∧ l2 = b1) ∨ (l1 = b1 ∧ l2 = a1) := by
            by_cases h1 : a1.val ≤ b1.val <;> by_cases h2 : l1.val ≤ l2.val
            · left; rw [min_eq_left h1, min_eq_left h2] at hmin; rw [max_eq_right h1, max_eq_right h2] at hmax
              exact ⟨Fin.ext hmin.symm, Fin.ext hmax.symm⟩
            · right; have h2' : l2.val ≤ l1.val := le_of_not_ge h2
              rw [min_eq_left h1, min_eq_right h2'] at hmin; rw [max_eq_right h1, max_eq_left h2'] at hmax
              exact ⟨Fin.ext hmax.symm, Fin.ext hmin.symm⟩
            · right; have h1' : b1.val ≤ a1.val := le_of_not_ge h1
              rw [min_eq_right h1', min_eq_left h2] at hmin; rw [max_eq_left h1', max_eq_right h2] at hmax
              exact ⟨Fin.ext hmin.symm, Fin.ext hmax.symm⟩
            · left; have h1' : b1.val ≤ a1.val := le_of_not_ge h1; have h2' : l2.val ≤ l1.val := le_of_not_ge h2
              rw [min_eq_right h1', min_eq_right h2'] at hmin; rw [max_eq_left h1', max_eq_left h2'] at hmax
              exact ⟨Fin.ext hmax.symm, Fin.ext hmin.symm⟩
          rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [σ1.symm_apply_apply, σ1.symm_apply_apply]; exact crossPairIdx_ofIdx ⟨e0, he0_lt⟩
          · rw [σ1.symm_apply_apply, σ1.symm_apply_apply, crossPairIdx_comm]; exact crossPairIdx_ofIdx ⟨e0, he0_lt⟩
        · rintro ⟨hbr', heq0⟩
          have hbr : l1.val / 4 ≠ l2.val / 4 := hbr_iff.mpr hbr'
          refine ⟨hbr, ?_⟩
          have hp := congrArg crossPairOfIdx heq0
          rw [crossPairOfIdx_crossPairIdx _ _ hbr'] at hp
          rcases Prod.mk.inj hp with ⟨hmin, hmax⟩
          have hset : (σ1.symm.applyLeaf l1 = a0 ∧ σ1.symm.applyLeaf l2 = b0) ∨
                      (σ1.symm.applyLeaf l1 = b0 ∧ σ1.symm.applyLeaf l2 = a0) := by
            by_cases h1 : (σ1.symm.applyLeaf l1).val ≤ (σ1.symm.applyLeaf l2).val
            · left; rw [min_eq_left h1] at hmin; rw [max_eq_right h1] at hmax
              exact ⟨Fin.ext hmin, Fin.ext hmax⟩
            · right; have h1' : (σ1.symm.applyLeaf l2).val ≤ (σ1.symm.applyLeaf l1).val := le_of_not_ge h1
              rw [min_eq_right h1'] at hmin; rw [max_eq_left h1'] at hmax
              exact ⟨Fin.ext hmax, Fin.ext hmin⟩
          rcases hset with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
          · have h1 : l1 = a1 := by dsimp [a1]; rw [← hl1, σ1.apply_symm_apply]
            have h2 : l2 = b1 := by dsimp [b1]; rw [← hl2, σ1.apply_symm_apply]
            rw [h1, h2]
          · have h1 : l1 = b1 := by dsimp [b1]; rw [← hl1, σ1.apply_symm_apply]
            have h2 : l2 = a1 := by dsimp [a1]; rw [← hl2, σ1.apply_symm_apply]
            rw [h1, h2, crossPairIdx_comm]
      constructor
      · rintro ⟨hbr, hE1b | heq⟩
        · have h1 : EOfMask E1 l1 l2 = true := (EOfMask_eq_iff_testBit E1 l1 l2).mpr ⟨hbr, hE1b⟩
          rw [hE1] at h1
          exact (EOfMask_eq_iff_testBit E _ _).mp (hE'_sub _ _ h1)
        · have ⟨hbr', heq0⟩ := hidx_iff.mp ⟨hbr, heq⟩
          exact ⟨hbr', heq0 ▸ he0_bit⟩
      · rintro ⟨hbr', hEb⟩
        have hbr : l1.val / 4 ≠ l2.val / 4 := hbr_iff.mpr hbr'
        by_cases heq0 : crossPairIdx (σ1.symm.applyLeaf l1).val (σ1.symm.applyLeaf l2).val = e0
        · exact ⟨hbr, Or.inr (hidx_iff.mpr ⟨hbr', heq0⟩).2⟩
        · have hE'b : E'.testBit (crossPairIdx (σ1.symm.applyLeaf l1).val (σ1.symm.applyLeaf l2).val) = true := by
            rw [hE'_bit]; simp [heq0, hEb]
          have h1 : EOfMask E1 l1 l2 = true := by
            rw [hE1]; exact (EOfMask_eq_iff_testBit E' _ _).mpr ⟨hbr', hE'b⟩
          exact ⟨hbr, Or.inl ((EOfMask_eq_iff_testBit E1 l1 l2).mp h1).2⟩
    have hE1_add_adm : isAdmissibleEdgeGraph (EOfMask (E1 ||| (1 <<< e1))) := by
      have hfun : EOfMask (E1 ||| (1 <<< e1)) =
          fun l1 l2 => EOfMask E (σ1.symm.applyLeaf l1) (σ1.symm.applyLeaf l2) := by
        funext l1 l2; exact hE1_add_eq l1 l2
      rw [hfun]
      exact isAdmissibleEdgeGraph_aut σ1 hEadm
    rcases all_orbits_ext_ok r1 hr1 with ⟨acts, hacts⟩
    rcases checkOrbitExt_spec F1 E1 acts hacts e1 he1_lt he1_not he1_fa he1_fb hE1_add_adm with
      ⟨r2, hr2, code2, hF2, hE2⟩
    let σ2 := autOfNat code2
    refine ⟨r2, hr2, σ2.comp σ1, ?_, ?_⟩
    · intro l
      rw [← hF2, FOfMask_applyPermF, hF1, Tree3Aut.comp_symm_applyLeaf]
    · intro l1 l2
      rw [← hE2, EOfMask_applyPermE, hE1_add_eq, Tree3Aut.comp_symm_applyLeaf, Tree3Aut.comp_symm_applyLeaf]

end CubicGirth
