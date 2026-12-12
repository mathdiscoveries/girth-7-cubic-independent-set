module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset SimpleGraph

/-! ## Local depth-2 and depth-3 ball structure in high-girth cubic graphs

For any finite simple 3-regular graph `G` on `Fin n`:
- If `6 ≤ G.egirth`, every vertex `v` has a depth-2 ball `Depth2Ball G v` of 10 distinct
  vertices `{v, u_i, w_{ij}}` forming an induced tree in `G`.
- If `7 ≤ G.egirth`, every vertex `v` has a depth-3 ball `Depth3Ball G v` of 22 distinct
  vertices `{v, u_i, w_{ij}, x_{ijk}}` whose only possible non-tree edges in `G` are
  between leaves `x_{i₁ j₁ k₁}` and `x_{i₂ j₂ k₂}` with `i₁ ≠ i₂`, with leaf-edge degree
  at most 2 and induced girth at least 7.
- If `8 ≤ G.egirth`, `Depth3Ball G v` has zero leaf edges (it is an induced 22-vertex tree).
-/

/-! ### Cycle exclusion helpers from `G.egirth` -/

/-- Closing a path `p : G.Walk u w` of length at least `2` with an edge `G.Adj w u` yields a
cycle of length `p.length + 1`, contradicting `p.length + 2 ≤ G.egirth`. -/
theorem no_adj_closing_path {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    (hg : (k : ℕ∞) ≤ G.egirth) {u w : Fin n} (p : G.Walk u w) (hp : p.IsPath)
    (hlen2 : 2 ≤ p.length) (hshort : p.length + 1 < k) (hclose : G.Adj w u) : False := by
  let c : G.Walk w w := Walk.cons hclose p
  have hmem_not : s(w, u) ∉ p.edges := by
    have hedge_mem : ∀ {x y z1 z2 : Fin n} (r : G.Walk x y),
        s(z1, z2) ∈ r.edges → z2 ∈ r.support := by
      intro x y z1 z2 r
      induction r with
      | nil => simp
      | @cons a b c hab rest ih =>
        rw [Walk.edges_cons, List.mem_cons, Walk.support_cons, List.mem_cons]
        rintro (heq | hrest)
        · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr (Walk.start_mem_support rest)
          · exact Or.inl rfl
        · exact Or.inr (ih hrest)
    intro hmem
    cases p with
    | nil => simp at hlen2
    | @cons _ b _ hab q =>
      rw [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmemq
      · have hbw : b = w := by
          have := Sym2.eq_iff.mp heq
          rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 (G.ne_of_adj hclose)
          · exact h1.symm
        subst hbw
        cases q with
        | nil => simp at hlen2
        | cons _ _ =>
          have hnd := hp.support_nodup
          rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support _)
      · have hnd := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hedge_mem q hmemq)
  have htrail : c.IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
    exact ⟨hmem_not, hp.isTrail.edges_nodup⟩
  have hcyc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨htrail, by simp [c], ?_⟩
    simpa [c] using hp.support_nodup
  have hle : (k : ℕ∞) ≤ c.length := (SimpleGraph.le_egirth.mp hg) w c hcyc
  have hclen : c.length = p.length + 1 := rfl
  rw [hclen] at hle
  have hnat : k ≤ p.length + 1 := by exact_mod_cast hle
  omega

theorem no_cycle3 {n : ℕ} {G : SimpleGraph (Fin n)} (hg : (4 : ℕ∞) ≤ G.egirth)
    {a b c : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := (G.ne_of_adj hca).symm
  let p : G.Walk a c := Walk.cons hab (Walk.cons hbc Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hne_ab, hne_bc, hne_ac]
  exact no_adj_closing_path hg p hp (by simp [p]) (by simp [p]) hca

theorem no_cycle4 {n : ℕ} {G : SimpleGraph (Fin n)} (hg : (5 : ℕ∞) ≤ G.egirth)
    {a b c d : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_cd : c ≠ d := G.ne_of_adj hcd
  have hne_ad : a ≠ d := (G.ne_of_adj hda).symm
  let p : G.Walk a d := Walk.cons hab (Walk.cons hbc (Walk.cons hcd Walk.nil))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hne_ab, hne_bc, hne_cd, hne_ad, hac, hbd]
  exact no_adj_closing_path hg p hp (by simp [p]) (by simp [p]) hda

theorem no_cycle5 {n : ℕ} {G : SimpleGraph (Fin n)} (hg : (6 : ℕ∞) ≤ G.egirth)
    {v0 v1 v2 v3 v4 : Fin n}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h40 : G.Adj v4 v0)
    (hnd : ([v0, v1, v2, v3, v4] : List (Fin n)).Nodup) : False := by
  let p : G.Walk v0 v4 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 Walk.nil)))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simpa [p] using hnd
  exact no_adj_closing_path hg p hp (by simp [p]) (by simp [p]) h40

theorem no_cycle6 {n : ℕ} {G : SimpleGraph (Fin n)} (hg : (7 : ℕ∞) ≤ G.egirth)
    {v0 v1 v2 v3 v4 v5 : Fin n}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List (Fin n)).Nodup) : False := by
  let p : G.Walk v0 v5 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 Walk.nil))))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simpa [p] using hnd
  exact no_adj_closing_path hg p hp (by simp [p]) (by simp [p]) h50

theorem no_cycle7 {n : ℕ} {G : SimpleGraph (Fin n)} (hg : (8 : ℕ∞) ≤ G.egirth)
    {v0 v1 v2 v3 v4 v5 v6 : Fin n}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h60 : G.Adj v6 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin n)).Nodup) : False := by
  let p : G.Walk v0 v6 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23
      (Walk.cons h34 (Walk.cons h45 (Walk.cons h56 Walk.nil)))))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simpa [p] using hnd
  exact no_adj_closing_path hg p hp (by simp [p]) (by simp [p]) h60

/-! ### Cubic neighbor extraction -/

/-- Any vertex `v` in a 3-regular graph has an enumeration `u : Fin 3 → Fin n` of its neighbors. -/
theorem exists_three_neighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (v : Fin n) :
    ∃ u : Fin 3 → Fin n, Function.Injective u ∧ ∀ z, G.Adj v z ↔ ∃ i, z = u i := by
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [G.card_neighborFinset_eq_degree]; exact hc v
  let e : G.neighborFinset v ≃ Fin 3 := Finset.equivFinOfCardEq hcard
  refine ⟨fun i => (e.symm i).1, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro z
    constructor
    · intro hadj
      have hz : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hadj
      refine ⟨e ⟨z, hz⟩, ?_⟩
      simp
    · rintro ⟨i, rfl⟩
      exact (G.mem_neighborFinset v _).mp (e.symm i).2

/-- Given an edge `G.Adj r s` in a 3-regular graph, `r` has two distinct neighbors other than `s`. -/
theorem exists_two_other_neighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) {r s : Fin n} (hrs : G.Adj r s) :
    ∃ c : Fin 2 → Fin n, Function.Injective c ∧ (∀ j, c j ≠ s) ∧
      ∀ z, G.Adj r z ↔ z = s ∨ ∃ j, z = c j := by
  have hs_mem : s ∈ G.neighborFinset r := (G.mem_neighborFinset r s).mpr hrs
  have hcard : ((G.neighborFinset r).erase s).card = 2 := by
    rw [Finset.card_erase_of_mem hs_mem, G.card_neighborFinset_eq_degree, hc r]
  let e : ((G.neighborFinset r).erase s) ≃ Fin 2 := Finset.equivFinOfCardEq hcard
  refine ⟨fun j => (e.symm j).1, ?_, ?_, ?_⟩
  · intro j1 j2 h
    exact e.symm.injective (Subtype.ext h)
  · intro j
    exact (Finset.mem_erase.mp (e.symm j).2).1
  · intro z
    constructor
    · intro hadj
      by_cases hzs : z = s
      · exact Or.inl hzs
      · right
        have hz : z ∈ (G.neighborFinset r).erase s :=
          Finset.mem_erase.mpr ⟨hzs, (G.mem_neighborFinset r z).mpr hadj⟩
        refine ⟨e ⟨z, hz⟩, ?_⟩
        simp
    · rintro (rfl | ⟨j, rfl⟩)
      · exact hrs
      · exact (G.mem_neighborFinset r _).mp (Finset.mem_erase.mp (e.symm j).2).2

/-! ### Depth-2 induced tree ball (`girth ≥ 6`) -/

/-- The embedded 10-vertex depth-2 ball `B_2(v)` around `v` in a cubic graph of girth `≥ 6`. -/
structure Depth2Ball {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) where
  u : Fin 3 → Fin n
  w : Fin 3 → Fin 2 → Fin n
  u_inj : Function.Injective u
  adj_v_iff : ∀ z, G.Adj v z ↔ ∃ i, z = u i
  w_inj : ∀ i, Function.Injective (w i)
  w_ne_v : ∀ i j, w i j ≠ v
  adj_u_iff : ∀ i z, G.Adj (u i) z ↔ z = v ∨ ∃ j, z = w i j
  w_ne_u : ∀ i j i', w i j ≠ u i'
  w_disj : ∀ i₁ j₁ i₂ j₂, w i₁ j₁ = w i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂
  not_adj_uu : ∀ i₁ i₂, ¬ G.Adj (u i₁) (u i₂)
  not_adj_vw : ∀ i j, ¬ G.Adj v (w i j)
  not_adj_uw_ne : ∀ i₁ i₂ j, i₁ ≠ i₂ → ¬ G.Adj (u i₁) (w i₂ j)
  not_adj_ww : ∀ i₁ j₁ i₂ j₂, ¬ G.Adj (w i₁ j₁) (w i₂ j₂)

theorem Depth2Ball.adj_v_u {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (B : Depth2Ball G v) (i : Fin 3) : G.Adj v (B.u i) :=
  (B.adj_v_iff _).mpr ⟨i, rfl⟩

theorem Depth2Ball.adj_u_w {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (B : Depth2Ball G v) (i : Fin 3) (j : Fin 2) : G.Adj (B.u i) (B.w i j) :=
  (B.adj_u_iff i _).mpr (Or.inr ⟨j, rfl⟩)

theorem Depth2Ball.v_ne_u {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (B : Depth2Ball G v) (i : Fin 3) : v ≠ B.u i :=
  G.ne_of_adj (B.adj_v_u i)

/-- The 10-vertex vertex set of `Depth2Ball G v`. -/
def ball2Finset {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} (B : Depth2Ball G v) :
    Finset (Fin n) :=
  ({v} : Finset (Fin n)) ∪
    Finset.univ.image B.u ∪
    Finset.univ.biUnion (fun i : Fin 3 => Finset.univ.image (B.w i))

theorem mem_ball2Finset_iff {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (B : Depth2Ball G v) (z : Fin n) :
    z ∈ ball2Finset B ↔ z = v ∨ (∃ i : Fin 3, z = B.u i) ∨ (∃ i : Fin 3, ∃ j : Fin 2, z = B.w i j) := by
  simp only [ball2Finset, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_biUnion]
  tauto

/-- Every vertex `v` in a cubic graph of girth `≥ 6` admits a `Depth2Ball G v`. -/
noncomputable def buildDepth2Ball {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (hg : (6 : ℕ∞) ≤ G.egirth) (v : Fin n) : Depth2Ball G v := by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hu_ex := exists_three_neighbors G hc v
  let u := Classical.choose hu_ex
  have hu_spec := Classical.choose_spec hu_ex
  have hu_inj : Function.Injective u := hu_spec.1
  have hadj_v : ∀ z, G.Adj v z ↔ ∃ i, z = u i := hu_spec.2
  have hadj_vu : ∀ i, G.Adj v (u i) := fun i => (hadj_v _).mpr ⟨i, rfl⟩
  have hw_ex : ∀ i : Fin 3, ∃ c : Fin 2 → Fin n, Function.Injective c ∧ (∀ j, c j ≠ v) ∧
      ∀ z, G.Adj (u i) z ↔ z = v ∨ ∃ j, z = c j :=
    fun i => exists_two_other_neighbors G hc (hadj_vu i).symm
  let w : Fin 3 → Fin 2 → Fin n := fun i => Classical.choose (hw_ex i)
  have hw_inj : ∀ i, Function.Injective (w i) := fun i => (Classical.choose_spec (hw_ex i)).1
  have hw_ne_v : ∀ i j, w i j ≠ v := fun i => (Classical.choose_spec (hw_ex i)).2.1
  have hadj_u : ∀ i z, G.Adj (u i) z ↔ z = v ∨ ∃ j, z = w i j :=
    fun i => (Classical.choose_spec (hw_ex i)).2.2
  have hadj_uw : ∀ i j, G.Adj (u i) (w i j) := fun i j => (hadj_u i _).mpr (Or.inr ⟨j, rfl⟩)
  have hnot_uu : ∀ i₁ i₂, ¬ G.Adj (u i₁) (u i₂) := fun i₁ i₂ h =>
    no_cycle3 hg4 (hadj_vu i₁) h (hadj_vu i₂).symm
  have hw_ne_u : ∀ i j i', w i j ≠ u i' := by
    intro i j i' h
    have h1 : G.Adj (u i) (u i') := h ▸ hadj_uw i j
    exact hnot_uu i i' h1
  have hnot_vw : ∀ i j, ¬ G.Adj v (w i j) := fun i j h =>
    no_cycle3 hg4 (hadj_vu i) (hadj_uw i j) h.symm
  have hw_disj : ∀ i₁ j₁ i₂ j₂, w i₁ j₁ = w i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ h
    by_cases hi : i₁ = i₂
    · subst hi
      exact ⟨rfl, hw_inj i₁ h⟩
    · exfalso
      have h1 : G.Adj (u i₂) (w i₁ j₁) := h ▸ hadj_uw i₂ j₂
      exact no_cycle4 hg5 (hadj_vu i₁) (hadj_uw i₁ j₁) h1.symm (hadj_vu i₂).symm
        (hw_ne_v i₁ j₁).symm (fun heq => hi (hu_inj heq))
  have hnot_uw_ne : ∀ i₁ i₂ j, i₁ ≠ i₂ → ¬ G.Adj (u i₁) (w i₂ j) := fun i₁ i₂ j hne hadj =>
    no_cycle4 hg5 (hadj_vu i₁) hadj (hadj_uw i₂ j).symm (hadj_vu i₂).symm
      (hw_ne_v i₂ j).symm (fun heq => hne (hu_inj heq))
  have hnot_ww : ∀ i₁ j₁ i₂ j₂, ¬ G.Adj (w i₁ j₁) (w i₂ j₂) := by
    intro i₁ j₁ i₂ j₂ hadj
    by_cases hi : i₁ = i₂
    · subst hi
      exact no_cycle3 hg4 (hadj_uw i₁ j₁) hadj (hadj_uw i₁ j₂).symm
    · have hnd : ([v, u i₁, w i₁ j₁, w i₂ j₂, u i₂] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨G.ne_of_adj (hadj_vu i₁), (hw_ne_v i₁ j₁).symm, (hw_ne_v i₂ j₂).symm,
            G.ne_of_adj (hadj_vu i₂)⟩,
          ⟨(hw_ne_u i₁ j₁ i₁).symm, (hw_ne_u i₂ j₂ i₁).symm, fun h => hi (hu_inj h)⟩,
          ⟨G.ne_of_adj hadj, hw_ne_u i₁ j₁ i₂⟩,
          hw_ne_u i₂ j₂ i₂⟩
      exact no_cycle5 hg (hadj_vu i₁) (hadj_uw i₁ j₁) hadj (hadj_uw i₂ j₂).symm (hadj_vu i₂).symm hnd
  exact
    { u := u, w := w, u_inj := hu_inj, adj_v_iff := hadj_v,
      w_inj := hw_inj, w_ne_v := hw_ne_v, adj_u_iff := hadj_u,
      w_ne_u := hw_ne_u, w_disj := hw_disj, not_adj_uu := hnot_uu,
      not_adj_vw := hnot_vw, not_adj_uw_ne := hnot_uw_ne, not_adj_ww := hnot_ww }

/-! ### Depth-3 ball (`girth ≥ 7`, and induced tree when `girth ≥ 8`) -/

/-- The embedded 22-vertex depth-3 ball `B_3(v)` around `v` in a cubic graph of girth `≥ 7`. -/
structure Depth3Ball {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) extends Depth2Ball G v where
  x : Fin 3 → Fin 2 → Fin 2 → Fin n
  x_inj : ∀ i j, Function.Injective (x i j)
  x_ne_u : ∀ i j k i', x i j k ≠ u i'
  x_ne_v : ∀ i j k, x i j k ≠ v
  x_ne_w : ∀ i j k i' j', x i j k ≠ w i' j'
  x_disj : ∀ i₁ j₁ k₁ i₂ j₂ k₂, x i₁ j₁ k₁ = x i₂ j₂ k₂ → i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂
  adj_w_iff : ∀ i j z, G.Adj (w i j) z ↔ z = u i ∨ ∃ k, z = x i j k
  not_adj_vx : ∀ i j k, ¬ G.Adj v (x i j k)
  not_adj_ux : ∀ i' i j k, ¬ G.Adj (u i') (x i j k)
  not_adj_wx_ne : ∀ i' j' i j k, (i' ≠ i ∨ j' ≠ j) → ¬ G.Adj (w i' j') (x i j k)
  not_adj_xx_same_branch : ∀ i j₁ k₁ j₂ k₂, ¬ G.Adj (x i j₁ k₁) (x i j₂ k₂)

theorem Depth3Ball.adj_w_x {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (B : Depth3Ball G v) (i : Fin 3) (j k : Fin 2) : G.Adj (B.w i j) (B.x i j k) :=
  (B.adj_w_iff i j _).mpr (Or.inr ⟨k, rfl⟩)

/-- Every vertex `v` in a cubic graph of girth `≥ 7` admits a `Depth3Ball G v`. -/
noncomputable def buildDepth3Ball {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (hg : (7 : ℕ∞) ≤ G.egirth) (v : Fin n) : Depth3Ball G v := by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg6 : (6 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  let B2 := buildDepth2Ball G hc hg6 v
  have hx_ex : ∀ (i : Fin 3) (j : Fin 2), ∃ c : Fin 2 → Fin n, Function.Injective c ∧
      (∀ k, c k ≠ B2.u i) ∧ ∀ z, G.Adj (B2.w i j) z ↔ z = B2.u i ∨ ∃ k, z = c k :=
    fun i j => exists_two_other_neighbors G hc (B2.adj_u_w i j).symm
  let x : Fin 3 → Fin 2 → Fin 2 → Fin n := fun i j => Classical.choose (hx_ex i j)
  have hx_inj : ∀ i j, Function.Injective (x i j) :=
    fun i j => (Classical.choose_spec (hx_ex i j)).1
  have hx_ne_ui : ∀ i j k, x i j k ≠ B2.u i :=
    fun i j => (Classical.choose_spec (hx_ex i j)).2.1
  have hadj_w : ∀ i j z, G.Adj (B2.w i j) z ↔ z = B2.u i ∨ ∃ k, z = x i j k :=
    fun i j => (Classical.choose_spec (hx_ex i j)).2.2
  have hadj_wx : ∀ i j k, G.Adj (B2.w i j) (x i j k) :=
    fun i j k => (hadj_w i j _).mpr (Or.inr ⟨k, rfl⟩)
  have hx_ne_v : ∀ i j k, x i j k ≠ v := by
    intro i j k h
    have h1 := hadj_wx i j k
    rw [h] at h1
    exact B2.not_adj_vw i j h1.symm
  have hx_ne_u : ∀ i j k i', x i j k ≠ B2.u i' := by
    intro i j k i' h
    by_cases hi : i' = i
    · subst i'; exact hx_ne_ui i j k h
    · have h1 := hadj_wx i j k
      rw [h] at h1
      exact B2.not_adj_uw_ne i' i j hi h1.symm
  have hx_ne_w : ∀ i j k i' j', x i j k ≠ B2.w i' j' := by
    intro i j k i' j' h
    have h1 := hadj_wx i j k
    rw [h] at h1
    exact B2.not_adj_ww i j i' j' h1
  have hnot_vx : ∀ i j k, ¬ G.Adj v (x i j k) := fun i j k hadj =>
    no_cycle4 hg5 (B2.adj_v_u i) (B2.adj_u_w i j) (hadj_wx i j k) hadj.symm
      (B2.w_ne_v i j).symm (hx_ne_u i j k i).symm
  have hnot_ux : ∀ i' i j k, ¬ G.Adj (B2.u i') (x i j k) := by
    intro i' i j k hadj
    by_cases hi : i' = i
    · subst i'
      exact no_cycle3 hg4 (B2.adj_u_w i j) (hadj_wx i j k) hadj.symm
    · have hnd : ([v, B2.u i, B2.w i j, x i j k, B2.u i'] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨B2.v_ne_u i, (B2.w_ne_v i j).symm, (hx_ne_v i j k).symm, B2.v_ne_u i'⟩,
          ⟨(B2.w_ne_u i j i).symm, (hx_ne_u i j k i).symm, fun h => hi (B2.u_inj h).symm⟩,
          ⟨(hx_ne_w i j k i j).symm, B2.w_ne_u i j i'⟩,
          hx_ne_u i j k i'⟩
      exact no_cycle5 hg6 (B2.adj_v_u i) (B2.adj_u_w i j) (hadj_wx i j k) hadj.symm
        (B2.adj_v_u i').symm hnd
  have hx_disj : ∀ i₁ j₁ k₁ i₂ j₂ k₂, x i₁ j₁ k₁ = x i₂ j₂ k₂ →
      i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
    intro i₁ j₁ k₁ i₂ j₂ k₂ h
    by_cases hi : i₁ = i₂
    · subst hi
      by_cases hj : j₁ = j₂
      · subst hj
        exact ⟨rfl, rfl, hx_inj i₁ j₁ h⟩
      · exfalso
        have h1 : G.Adj (B2.w i₁ j₂) (x i₁ j₁ k₁) := h ▸ hadj_wx i₁ j₂ k₂
        exact no_cycle4 hg5 (B2.adj_u_w i₁ j₁) (hadj_wx i₁ j₁ k₁) h1.symm
          (B2.adj_u_w i₁ j₂).symm (hx_ne_u i₁ j₁ k₁ i₁).symm
          (fun heq => hj (B2.w_disj i₁ j₁ i₁ j₂ heq).2)
    · exfalso
      have h1 : G.Adj (B2.w i₂ j₂) (x i₁ j₁ k₁) := h ▸ hadj_wx i₂ j₂ k₂
      have hnd : ([v, B2.u i₁, B2.w i₁ j₁, x i₁ j₁ k₁, B2.w i₂ j₂, B2.u i₂] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨B2.v_ne_u i₁, (B2.w_ne_v i₁ j₁).symm, (hx_ne_v i₁ j₁ k₁).symm,
            (B2.w_ne_v i₂ j₂).symm, B2.v_ne_u i₂⟩,
          ⟨(B2.w_ne_u i₁ j₁ i₁).symm, (hx_ne_u i₁ j₁ k₁ i₁).symm, (B2.w_ne_u i₂ j₂ i₁).symm,
            fun heq => hi (B2.u_inj heq)⟩,
          ⟨(hx_ne_w i₁ j₁ k₁ i₁ j₁).symm, fun heq => hi (B2.w_disj i₁ j₁ i₂ j₂ heq).1,
            B2.w_ne_u i₁ j₁ i₂⟩,
          ⟨hx_ne_w i₁ j₁ k₁ i₂ j₂, hx_ne_u i₁ j₁ k₁ i₂⟩,
          B2.w_ne_u i₂ j₂ i₂⟩
      exact no_cycle6 hg (B2.adj_v_u i₁) (B2.adj_u_w i₁ j₁) (hadj_wx i₁ j₁ k₁)
        h1.symm (B2.adj_u_w i₂ j₂).symm (B2.adj_v_u i₂).symm hnd
  have hnot_wx_ne : ∀ i' j' i j k, (i' ≠ i ∨ j' ≠ j) → ¬ G.Adj (B2.w i' j') (x i j k) := by
    intro i' j' i j k hne hadj
    by_cases hi : i' = i
    · subst hi
      have hj : j' ≠ j := hne.resolve_left (not_not.mpr rfl)
      exact no_cycle4 hg5 (B2.adj_u_w i' j') hadj (hadj_wx i' j k).symm (B2.adj_u_w i' j).symm
        (hx_ne_u i' j k i').symm (fun heq => hj (B2.w_disj i' j' i' j heq).2)
    · have hnd : ([v, B2.u i', B2.w i' j', x i j k, B2.w i j, B2.u i] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨B2.v_ne_u i', (B2.w_ne_v i' j').symm, (hx_ne_v i j k).symm,
            (B2.w_ne_v i j).symm, B2.v_ne_u i⟩,
          ⟨(B2.w_ne_u i' j' i').symm, (hx_ne_u i j k i').symm, (B2.w_ne_u i j i').symm,
            fun heq => hi (B2.u_inj heq)⟩,
          ⟨(hx_ne_w i j k i' j').symm, fun heq => hi (B2.w_disj i' j' i j heq).1,
            B2.w_ne_u i' j' i⟩,
          ⟨hx_ne_w i j k i j, hx_ne_u i j k i⟩,
          B2.w_ne_u i j i⟩
      exact no_cycle6 hg (B2.adj_v_u i') (B2.adj_u_w i' j') hadj (hadj_wx i j k).symm
        (B2.adj_u_w i j).symm (B2.adj_v_u i).symm hnd
  have hnot_xx_same : ∀ i j₁ k₁ j₂ k₂, ¬ G.Adj (x i j₁ k₁) (x i j₂ k₂) := by
    intro i j₁ k₁ j₂ k₂ hadj
    by_cases hj : j₁ = j₂
    · subst hj
      exact no_cycle3 hg4 (hadj_wx i j₁ k₁) hadj (hadj_wx i j₁ k₂).symm
    · have hnd : ([B2.u i, B2.w i j₁, x i j₁ k₁, x i j₂ k₂, B2.w i j₂] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨(B2.w_ne_u i j₁ i).symm, (hx_ne_u i j₁ k₁ i).symm, (hx_ne_u i j₂ k₂ i).symm,
            (B2.w_ne_u i j₂ i).symm⟩,
          ⟨(hx_ne_w i j₁ k₁ i j₁).symm, (hx_ne_w i j₂ k₂ i j₁).symm,
            fun heq => hj (B2.w_disj i j₁ i j₂ heq).2⟩,
          ⟨G.ne_of_adj hadj, hx_ne_w i j₁ k₁ i j₂⟩,
          hx_ne_w i j₂ k₂ i j₂⟩
      exact no_cycle5 hg6 (B2.adj_u_w i j₁) (hadj_wx i j₁ k₁) hadj (hadj_wx i j₂ k₂).symm
        (B2.adj_u_w i j₂).symm hnd
  exact
    { toDepth2Ball := B2, x := x, x_inj := hx_inj, x_ne_u := hx_ne_u,
      x_ne_v := hx_ne_v, x_ne_w := hx_ne_w, x_disj := hx_disj, adj_w_iff := hadj_w,
      not_adj_vx := hnot_vx, not_adj_ux := hnot_ux, not_adj_wx_ne := hnot_wx_ne,
      not_adj_xx_same_branch := hnot_xx_same }

/-- When `8 ≤ G.egirth`, `Depth3Ball G v` has ZERO leaf edges (every pair of leaves is non-adjacent). -/
theorem Depth3Ball.not_adj_xx_of_girth8 {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (B : Depth3Ball G v) (hg8 : (8 : ℕ∞) ≤ G.egirth)
    (i₁ : Fin 3) (j₁ k₁ : Fin 2) (i₂ : Fin 3) (j₂ k₂ : Fin 2) :
    ¬ G.Adj (B.x i₁ j₁ k₁) (B.x i₂ j₂ k₂) := by
  intro hadj
  by_cases hi : i₁ = i₂
  · subst hi
    exact B.not_adj_xx_same_branch i₁ j₁ k₁ j₂ k₂ hadj
  · have hnd :
        ([v, B.u i₁, B.w i₁ j₁, B.x i₁ j₁ k₁, B.x i₂ j₂ k₂, B.w i₂ j₂, B.u i₂] :
          List (Fin n)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨B.v_ne_u i₁, (B.w_ne_v i₁ j₁).symm, (B.x_ne_v i₁ j₁ k₁).symm,
          (B.x_ne_v i₂ j₂ k₂).symm, (B.w_ne_v i₂ j₂).symm, B.v_ne_u i₂⟩,
        ⟨(B.w_ne_u i₁ j₁ i₁).symm, (B.x_ne_u i₁ j₁ k₁ i₁).symm, (B.x_ne_u i₂ j₂ k₂ i₁).symm,
          (B.w_ne_u i₂ j₂ i₁).symm, fun heq => hi (B.u_inj heq)⟩,
        ⟨(B.x_ne_w i₁ j₁ k₁ i₁ j₁).symm, (B.x_ne_w i₂ j₂ k₂ i₁ j₁).symm,
          fun heq => hi (B.w_disj i₁ j₁ i₂ j₂ heq).1, B.w_ne_u i₁ j₁ i₂⟩,
        ⟨G.ne_of_adj hadj, B.x_ne_w i₁ j₁ k₁ i₂ j₂, B.x_ne_u i₁ j₁ k₁ i₂⟩,
        ⟨B.x_ne_w i₂ j₂ k₂ i₂ j₂, B.x_ne_u i₂ j₂ k₂ i₂⟩,
        B.w_ne_u i₂ j₂ i₂⟩
    exact no_cycle7 hg8 (B.adj_v_u i₁) (B.adj_u_w i₁ j₁) (B.adj_w_x i₁ j₁ k₁) hadj
      (B.adj_w_x i₂ j₂ k₂).symm (B.adj_u_w i₂ j₂).symm (B.adj_v_u i₂).symm hnd

end CubicGirth
