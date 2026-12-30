module

public import CubicGirth.HardCore

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Oriented-edge mass transport and spatial Markov ball splitting

For any finite simple graph `G` on `Fin n`, any side-type invariant `sideOf I r s`, and any
pair of side types `(A, B)`:

1. Summing `#{u adjacent to v : sideOf I v u = A ∧ sideOf I u v = B}` over all `v` equals
   the corresponding sum with `(A, B)` swapped, for every independent set `I`.
2. Splitting every independent set `I` of `G` across any vertex ball `B ⊆ Fin n` into
   `J = I \ B` (independent outside `B`) and `S = I ∩ B` (independent inside `B` with no
   adjacency to `J`) factors `t ^ |I| = t ^ |J| * t ^ |S|`.

Combining (1) and (2) gives weak duality for both the depth-2 and depth-3 local-view LPs.
-/

/-- Number of neighbors `u` of `v` whose oriented edge `(v, u)` has type `(A, B)` under `I`. -/
def edgeCountPair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Side : Type} [DecidableEq Side]
    (sideOf : Finset (Fin n) → Fin n → Fin n → Side)
    (I : Finset (Fin n)) (v : Fin n) (A B : Side) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => G.Adj v u ∧ sideOf I v u = A ∧ sideOf I u v = B)).card

/-- Oriented-edge mass transport: reversing `(v, u) ↦ (u, v)` swaps `(A, B)` and `(B, A)`. -/
theorem sum_edgeCountPair_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Side : Type} [DecidableEq Side]
    (sideOf : Finset (Fin n) → Fin n → Fin n → Side)
    (I : Finset (Fin n)) (A B : Side) :
    ∑ v : Fin n, edgeCountPair G sideOf I v A B =
      ∑ v : Fin n, edgeCountPair G sideOf I v B A := by
  have hrew : ∀ (X Y : Side),
      ∑ v : Fin n, edgeCountPair G sideOf I v X Y =
        ∑ v : Fin n, ∑ u : Fin n,
          if G.Adj v u ∧ sideOf I v u = X ∧ sideOf I u v = Y then 1 else 0 := by
    intro X Y
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold edgeCountPair
    rw [Finset.card_filter]
  rw [hrew A B, hrew B A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hiff :
      (G.Adj v u ∧ sideOf I v u = A ∧ sideOf I u v = B) ↔
        (G.Adj u v ∧ sideOf I u v = B ∧ sideOf I v u = A) := by
    rw [G.adj_comm]
    tauto
  simp only [hiff]

/-- Weighted sum of oriented-edge type imbalances vanishes identically over all `v` and `I`. -/
theorem sum_weighted_edgeDiff_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Side : Type} [DecidableEq Side]
    (sideOf : Finset (Fin n) → Fin n → Fin n → Side)
    (A B : Side) (t : ℝ) :
    ∑ v : Fin n, ∑ I ∈ indepSets G,
        t ^ I.card *
          ((edgeCountPair G sideOf I v A B : ℝ) - (edgeCountPair G sideOf I v B A : ℝ)) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hEq :
      (∑ v : Fin n, (edgeCountPair G sideOf I v A B : ℝ)) =
        ∑ v : Fin n, (edgeCountPair G sideOf I v B A : ℝ) := by
    exact_mod_cast sum_edgeCountPair_symm G sideOf I A B
  rw [hEq, sub_self, mul_zero]

/-- Independent sets of `G` disjoint from a ball `B`. -/
def outerIndepSets {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (indepSets G).filter (fun J => Disjoint J B)

/-- Independent subsets `S ⊆ B` compatible with an outside independent set `J`. -/
def innerIndepSets {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B J : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  B.powerset.filter (fun S =>
    G.IsIndepSet (S : Set (Fin n)) ∧ ∀ x ∈ S, ∀ y ∈ J, ¬ G.Adj x y)

theorem union_mem_indepSets_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {B J S : Finset (Fin n)} (hJ : J ∈ outerIndepSets G B) (hSB : S ⊆ B) :
    J ∪ S ∈ indepSets G ↔ S ∈ innerIndepSets G B J := by
  rw [outerIndepSets, Finset.mem_filter, mem_indepSets] at hJ
  rw [mem_indepSets, innerIndepSets, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro hU
    refine ⟨hSB, ?_, ?_⟩
    · intro x hx y hy hne hadj
      exact hU (Finset.mem_coe.mpr (Finset.mem_union_right J hx))
        (Finset.mem_coe.mpr (Finset.mem_union_right J hy)) hne hadj
    · intro x hx y hy hadj
      have hne : x ≠ y := G.ne_of_adj hadj
      exact hU (Finset.mem_coe.mpr (Finset.mem_union_right J hx))
        (Finset.mem_coe.mpr (Finset.mem_union_left S hy)) hne hadj
  · rintro ⟨_, hS, hcross⟩
    intro x hx y hy hne hadj
    rw [Finset.mem_coe, Finset.mem_union] at hx hy
    rcases hx with hxJ | hxS <;> rcases hy with hyJ | hyS
    · exact hJ.1 hxJ hyJ hne hadj
    · exact hcross y hyS x hxJ hadj.symm
    · exact hcross x hxS y hyJ hadj
    · exact hS hxS hyS hne hadj

/-- Spatial Markov factorization across any vertex ball `B ⊆ Fin n`. -/
theorem sum_indepSets_split_ball {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (t : ℝ) (g : Finset (Fin n) → ℝ) :
    ∑ I ∈ indepSets G, t ^ I.card * g I =
      ∑ J ∈ outerIndepSets G B,
        t ^ J.card * ∑ S ∈ innerIndepSets G B J, t ^ S.card * g (J ∪ S) := by
  have hsigma :
      ∑ J ∈ outerIndepSets G B,
          t ^ J.card * ∑ S ∈ innerIndepSets G B J, t ^ S.card * g (J ∪ S) =
        ∑ p ∈ (outerIndepSets G B).sigma (fun J => innerIndepSets G B J),
          t ^ (p.1 ∪ p.2).card * g (p.1 ∪ p.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [outerIndepSets, Finset.mem_filter] at hJ
    rw [innerIndepSets, Finset.mem_filter, Finset.mem_powerset] at hS
    have hdisj : Disjoint J S := Disjoint.mono_right hS.1 hJ.2
    rw [Finset.card_union_of_disjoint hdisj, pow_add]
    ring
  rw [hsigma]
  refine Finset.sum_nbij'
    (fun I => ⟨I \ B, I ∩ B⟩)
    (fun p => p.1 ∪ p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_sigma]
    have hJ : I \ B ∈ outerIndepSets G B := by
      rw [outerIndepSets, Finset.mem_filter, mem_indepSets]
      refine ⟨?_, Finset.sdiff_disjoint⟩
      have hI' := (mem_indepSets G).mp hI
      intro x hx y hy hne hadj
      exact hI' (Finset.mem_coe.mpr (Finset.sdiff_subset hx))
        (Finset.mem_coe.mpr (Finset.sdiff_subset hy)) hne hadj
    refine ⟨hJ, ?_⟩
    rw [← union_mem_indepSets_iff G hJ Finset.inter_subset_right]
    rwa [Finset.sdiff_union_inter]
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hSB : p.2 ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hp.2).1
    exact (union_mem_indepSets_iff G hp.1 hSB).mpr hp.2
  · intro I _
    exact Finset.sdiff_union_inter I B
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hJB : Disjoint p.1 B := (Finset.mem_filter.mp hp.1).2
    have hSB : p.2 ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hp.2).1
    ext1
    · dsimp
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hnb⟩
        · exact h1
        · exact absurd (hSB h2) hnb
      · intro hz
        exact ⟨Or.inl hz, Finset.disjoint_left.mp hJB hz⟩
    · dsimp
      rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp hJB, Finset.empty_union,
          Finset.inter_eq_left.mpr hSB]
  · intro I _
    rw [Finset.sdiff_union_inter]

/-- Weak duality template: if `t ≥ 0` and for every vertex `v` with its assigned ball `B(v)`
and every outside independent set `J ∈ outerIndepSets G (B v)` we have
`0 ≤ ∑ S ∈ innerIndepSets G (B v) J, t ^ S.card * (u - (if v ∈ J ∪ S then 1 else 0) - ∑ p, nu p * edgeDiff(J ∪ S, v, p))`,
then summing over all `v` cancels the mass-transport terms and yields
`∑ v, vertexWeight G v t ≤ n * u * indepPoly G t`. -/
theorem weak_duality_from_local_ball {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Side : Type} [DecidableEq Side]
    (sideOf : Finset (Fin n) → Fin n → Fin n → Side)
    {k : ℕ} (pairA pairB : Fin k → Side)
    (B : Fin n → Finset (Fin n))
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ) (nu : Fin k → ℝ)
    (hlocal : ∀ (v : Fin n) (J : Finset (Fin n)), J ∈ outerIndepSets G (B v) →
      0 ≤ ∑ S ∈ innerIndepSets G (B v) J,
        t ^ S.card *
          (u - (if v ∈ J ∪ S then (1 : ℝ) else 0) -
            ∑ j : Fin k, nu j *
              ((edgeCountPair G sideOf (J ∪ S) v (pairA j) (pairB j) : ℝ) -
               (edgeCountPair G sideOf (J ∪ S) v (pairB j) (pairA j) : ℝ)))) :
    ∑ v : Fin n, vertexWeight G v t ≤ (n : ℝ) * u * indepPoly G t := by
  have hnonneg :
      0 ≤ ∑ v : Fin n, ∑ I ∈ indepSets G,
        t ^ I.card *
          (u - (if v ∈ I then (1 : ℝ) else 0) -
            ∑ j : Fin k, nu j *
              ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
               (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ))) := by
    refine Finset.sum_nonneg fun v _ => ?_
    rw [sum_indepSets_split_ball G (B v) t]
    exact Finset.sum_nonneg fun J hJ =>
      mul_nonneg (pow_nonneg ht J.card) (hlocal v J hJ)
  have htrans :
      ∑ v : Fin n, ∑ I ∈ indepSets G,
          t ^ I.card *
            ∑ j : Fin k, nu j *
              ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
               (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ)) = 0 := by
    have h1 : ∀ (v : Fin n) (I : Finset (Fin n)),
        t ^ I.card *
          ∑ j : Fin k, nu j *
            ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
             (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ)) =
        ∑ j : Fin k, nu j * (t ^ I.card *
            ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
             (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ))) := by
      intro v I
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 :
        ∑ I ∈ indepSets G, ∑ v : Fin n, ∑ j : Fin k,
            nu j * (t ^ I.card *
              ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
               (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ))) =
        ∑ j : Fin k, nu j *
          ∑ v : Fin n, ∑ I ∈ indepSets G,
            t ^ I.card *
              ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
               (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ)) := by
      trans (∑ I ∈ indepSets G, ∑ j : Fin k, ∑ v : Fin n,
          nu j * (t ^ I.card *
            ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
             (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ))))
      · exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
    rw [h2]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [sum_weighted_edgeDiff_eq_zero G sideOf (pairA j) (pairB j) t, mul_zero]
  have hsplit :
      ∑ v : Fin n, ∑ I ∈ indepSets G,
        t ^ I.card *
          (u - (if v ∈ I then (1 : ℝ) else 0) -
            ∑ j : Fin k, nu j *
              ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
               (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ))) =
      (n : ℝ) * u * indepPoly G t - ∑ v : Fin n, vertexWeight G v t -
        ∑ v : Fin n, ∑ I ∈ indepSets G,
          t ^ I.card *
            ∑ j : Fin k, nu j *
              ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
               (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ)) := by
    have hinner : ∀ (v : Fin n),
        ∑ I ∈ indepSets G,
          t ^ I.card *
            (u - (if v ∈ I then (1 : ℝ) else 0) -
              ∑ j : Fin k, nu j *
                ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
                 (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ))) =
        u * indepPoly G t - vertexWeight G v t -
          ∑ I ∈ indepSets G,
            t ^ I.card *
              ∑ j : Fin k, nu j *
                ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
                 (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ)) := by
      intro v
      have hsub1 : ∀ I ∈ indepSets G,
          t ^ I.card *
            (u - (if v ∈ I then (1 : ℝ) else 0) -
              ∑ j : Fin k, nu j *
                ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
                 (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ))) =
          u * t ^ I.card - (if v ∈ I then t ^ I.card else 0) -
            t ^ I.card *
              ∑ j : Fin k, nu j *
                ((edgeCountPair G sideOf I v (pairA j) (pairB j) : ℝ) -
                 (edgeCountPair G sideOf I v (pairB j) (pairA j) : ℝ)) := by
        intro I _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hsub1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
      rfl
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hsplit, htrans, sub_zero] at hnonneg
  linarith

end CubicGirth
