module

public import CubicGirth.Bernstein
public import CubicGirth.LocalBall
public import CubicGirth.MassTransport
public import CubicGirth.Poly

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Depth-2 local-view LP and self-contained head bound on `[0, 1/32]`

For every finite simple cubic graph `G` on `Fin n` (`n > 0`) with `6 ≤ G.egirth`
(covering both girth `≥ 7` and girth `≥ 8`), this module proves an exact pure-kernel upper bound
on `Real.log (indepPoly G (1/32)) / n` using all 27 ordered triples of available leaf counts
(10 configurations up to branch permutation) and a
single degree-7 polynomial dual on `[0, 1/32]`, eliminating any external citation to
Perarnau–Perkins Theorem 5.
-/

/-! ### Depth-2 side-type invariant -/

/-- Oriented-edge side type at depth 2: number of neighbors `c ≠ s` of `r` having no neighbor
`d ≠ r` inside `I`. In a cubic graph this takes values in `{0, 1, 2}`. -/
def sideOf2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) (r s : Fin n) : Fin 3 :=
  let cnt := (((G.neighborFinset r).erase s).filter (fun c =>
    ∀ d ∈ (G.neighborFinset c).erase r, d ∉ I)).card
  if h : cnt < 3 then ⟨cnt, h⟩ else ⟨2, by decide⟩

theorem sideOf2_val {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (I : Finset (Fin n)) {r s : Fin n} (hrs : G.Adj r s) :
    (sideOf2 G I r s).val =
      (((G.neighborFinset r).erase s).filter (fun c =>
        ∀ d ∈ (G.neighborFinset c).erase r, d ∉ I)).card := by
  unfold sideOf2
  have hs : s ∈ G.neighborFinset r := (G.mem_neighborFinset r s).mpr hrs
  have hle : (((G.neighborFinset r).erase s).filter (fun c =>
      ∀ d ∈ (G.neighborFinset c).erase r, d ∉ I)).card ≤ 2 := by
    calc
      _ ≤ ((G.neighborFinset r).erase s).card := Finset.card_filter_le _ _
      _ = 2 := by rw [Finset.card_erase_of_mem hs, G.card_neighborFinset_eq_degree, hc r]
  have hlt : (((G.neighborFinset r).erase s).filter (fun c =>
      ∀ d ∈ (G.neighborFinset c).erase r, d ∉ I)).card < 3 := by omega
  dsimp only
  simp only [hlt, ↓reduceDIte]

/-- The 3 ordered pairs `(A, B)` with `0 ≤ A < B < 3`. -/
def d2PairA : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

def d2PairB : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

/-! ### Exact depth-2 polynomials for any branch-availability triple `(k0, k1, k2)` -/

/-- Weight polynomial of leaf subsets of a single depth-2 branch with `k` available leaves
that either leave `u_i` free (`free = true`, weight `1`) or block `u_i` (`free = false`,
weight `(1 + t)^k - 1`). -/
def d2BranchWeight (k : ℕ) (free : Bool) : List ℤ :=
  if free then [1] else polySub (polyPow [1, 1] k) [1]

theorem polyEvalInt_d2BranchWeight (k : ℕ) (free : Bool) (t : ℝ) :
    polyEvalInt (d2BranchWeight k free) t =
      if free then 1 else (1 + t) ^ k - 1 := by
  cases free with
  | true => simp [d2BranchWeight, polyEvalInt]
  | false =>
    simp only [d2BranchWeight, Bool.false_eq_true, ↓reduceIte, polyEvalInt_sub, polyEvalInt_pow]
    have h11 : polyEvalInt [1, 1] t = 1 + t := by
      simp [polyEvalInt, Finset.sum_range_succ]
    have h1 : polyEvalInt [1] t = 1 := by simp [polyEvalInt]
    rw [h11, h1]

/-- For `m : Fin 3 → Bool` (`m i = true` means `u_i` is unblocked by leaves), the interior
weight polynomials `(I(m), Iv(m))`:
`Iv(m) = t`, `I(m) = (1 + t)^(# free u_i) + t`. -/
def d2InteriorZ (m0 m1 m2 : Bool) : List ℤ :=
  let cnt := (if m0 then 1 else 0) + (if m1 then 1 else 0) + (if m2 then 1 else 0)
  polyAdd (polyPow [1, 1] cnt) [0, 1]

def d2InteriorZv : List ℤ := [0, 1]

/-- Exact integer polynomials `(Z, Zv, D01, D02, D12)` for a depth-2 triple `(k0, k1, k2)`. -/
def d2TriplePolys (k0 k1 k2 : ℕ) : List ℤ × List ℤ × List ℤ × List ℤ × List ℤ :=
  let init : List ℤ × List ℤ × List ℤ × List ℤ × List ℤ := ([], [], [], [], [])
  ([false, true]).foldl (fun acc m0 =>
    ([false, true]).foldl (fun acc m1 =>
      ([false, true]).foldl (fun acc m2 =>
        let w := polyMul (d2BranchWeight k0 m0)
          (polyMul (d2BranchWeight k1 m1) (d2BranchWeight k2 m2))
        let im := d2InteriorZ m0 m1 m2
        let termZ := polyMul w im
        let termZv := polyMul w d2InteriorZv
        let a0 := (if m1 then 1 else 0) + (if m2 then 1 else 0)
        let a1 := (if m0 then 1 else 0) + (if m2 then 1 else 0)
        let a2 := (if m0 then 1 else 0) + (if m1 then 1 else 0)
        let coeff (A B : ℕ) : ℤ :=
          ((if a0 == A && k0 == B then (1 : ℤ) else 0) -
           (if a0 == B && k0 == A then (1 : ℤ) else 0)) +
          ((if a1 == A && k1 == B then (1 : ℤ) else 0) -
           (if a1 == B && k1 == A then (1 : ℤ) else 0)) +
          ((if a2 == A && k2 == B then (1 : ℤ) else 0) -
           (if a2 == B && k2 == A then (1 : ℤ) else 0))
        (polyAdd acc.1 termZ,
         polyAdd acc.2.1 termZv,
         polyAdd acc.2.2.1 (polyScale (coeff 0 1) termZ),
         polyAdd acc.2.2.2.1 (polyScale (coeff 0 2) termZ),
         polyAdd acc.2.2.2.2 (polyScale (coeff 1 2) termZ))) acc) acc) init

/-! ### Exact degree-7 certificate on `[0, 1/32]` (ZERO Perarnau–Perkins dependency) -/

def d2Scale : ℤ := 1000000000000

def d2HeadU : List ℤ :=
  [0, 1000000000000, -3999998891261, 18999913802904, -97975508103212,
   527847549548164, -2759532065449208, 10289931989408600]

def d2HeadNu0 : List ℤ :=
  [0, 0, -7441599, -1001643623674, 9090496396100,
   -107758131201547, 2245000308161064, -26481785834233908]

def d2HeadNu1 : List ℤ :=
  [0, 0, -53842, -1999958982832, 18988887790655,
   -132649712856351, 771790370698252, -2846334937573117]

def d2HeadNu2 : List ℤ :=
  [0, 0, 30829, -1000018510483, 10001837767745,
   -73901530201987, 465990320351480, -2007820604330727]

/-- Exact slack polynomial `d2Scale * (u(t) Z - Zv - ∑ nu_j(t) D_j)` for triple `(k0, k1, k2)`. -/
def d2SlackPoly (k0 k1 k2 : ℕ) : List ℤ :=
  let r := d2TriplePolys k0 k1 k2
  let s0 := polySub (polyMul d2HeadU r.1) (polyScale d2Scale r.2.1)
  let s1 := polySub s0 (polyMul d2HeadNu0 r.2.2.1)
  let s2 := polySub s1 (polyMul d2HeadNu1 r.2.2.2.1)
  polySub s2 (polyMul d2HeadNu2 r.2.2.2.2)

/-- Quotient after factoring out `t^2`: `S(t) = t^2 * d2SlackQuot(t)`. -/
def d2SlackQuot (k0 k1 k2 : ℕ) : List ℤ :=
  (d2SlackPoly k0 k1 k2).drop 2

/-- Pure-kernel check that for ALL `27` triples `(k0, k1, k2) ∈ {0, 1, 2}^3`:
1. `S[0] = 0 ∧ S[1] = 0`,
2. `(d2SlackQuot k0 k1 k2).length ≤ 13`, and
3. Every degree-12 Bernstein coefficient on `[0, 1/32]` is nonnegative. -/
def d2CheckAll27 : Bool :=
  (List.range 3).all fun k0 =>
    (List.range 3).all fun k1 =>
      (List.range 3).all fun k2 =>
        let sp := d2SlackPoly k0 k1 k2
        let sq := sp.drop 2
        polyAt sp 0 == 0 && polyAt sp 1 == 0 && sq.length ≤ 13 &&
        (List.range 13).all fun i =>
          0 ≤ ∑ m ∈ Finset.range 13, polyAt sq m * (bernsteinEntryFast 0 1 32 12 i m : ℤ)

set_option maxHeartbeats 2000000 in
theorem d2CheckAll27_true : d2CheckAll27 = true := by
  decide

/-- Real polynomial positivity of `d2SlackPoly k0 k1 k2` on `[0, 1/32]` for every
`k0, k1, k2 < 3`. -/
theorem d2SlackPoly_nonneg (k0 k1 k2 : ℕ) (hk0 : k0 < 3) (hk1 : k1 < 3) (hk2 : k2 < 3)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (1 : ℝ) / 32) :
    0 ≤ polyEvalInt (d2SlackPoly k0 k1 k2) t := by
  have hall := d2CheckAll27_true
  unfold d2CheckAll27 at hall
  rw [List.all_eq_true] at hall
  have h0 := hall k0 (List.mem_range.mpr hk0)
  rw [List.all_eq_true] at h0
  have h1 := h0 k1 (List.mem_range.mpr hk1)
  rw [List.all_eq_true] at h1
  have h2 := h1 k2 (List.mem_range.mpr hk2)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h2
  rcases h2 with ⟨⟨⟨hz0, hz1⟩, hlen⟩, hbern⟩
  have hfactor : polyEvalInt (d2SlackPoly k0 k1 k2) t = t ^ 2 * polyEvalInt ((d2SlackPoly k0 k1 k2).drop 2) t :=
    polyEvalInt_drop2 (d2SlackPoly k0 k1 k2) 12 hz0 hz1 hlen t
  rw [hfactor]
  refine mul_nonneg (sq_nonneg t) ?_
  rw [polyEvalInt_eq_sum ((d2SlackPoly k0 k1 k2).drop 2) 12 hlen]
  have hB : ∀ i ∈ Finset.range 13,
      (0 : ℤ) ≤ ∑ m ∈ Finset.range 13,
        polyAt ((d2SlackPoly k0 k1 k2).drop 2) m * (bernsteinEntry 0 1 32 12 i m : ℤ) := by
    intro i hi
    have hb := hbern i (List.mem_range.mpr (Finset.mem_range.mp hi))
    simpa only [bernsteinEntryFast_eq] using hb
  exact poly_nonneg_of_bernstein_nonneg 0 1 32 12 (by decide) (by decide)
    (polyAt ((d2SlackPoly k0 k1 k2).drop 2)) hB
    (by simpa using ht0) (by simpa using ht1)

/-! ### Linking `innerIndepSets G (ball2Finset B) J` to `d2TriplePolys` -/

/-- Set of leaf indices `j` for leaves `B.w i j` (`j : Fin 2`) on branch `i` unblocked by outside set `J`. -/
def availLeaves2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v : Fin n} (B : Depth2Ball G v) (J : Finset (Fin n)) (i : Fin 3) : Finset (Fin 2) :=
  Finset.univ.filter (fun j : Fin 2 => ∀ y ∈ J, ¬ G.Adj (B.w i j) y)

/-- Explicit evaluation of `d2TriplePolys` as a sum over `m : Fin 3 → Bool`. -/
private theorem d2TriplePolys_eval (k0 k1 k2 : ℕ) (t : ℝ)
    (u nu0 nu1 nu2 : ℝ) :
    u * polyEvalInt (d2TriplePolys k0 k1 k2).1 t -
      polyEvalInt (d2TriplePolys k0 k1 k2).2.1 t -
      nu0 * polyEvalInt (d2TriplePolys k0 k1 k2).2.2.1 t -
      nu1 * polyEvalInt (d2TriplePolys k0 k1 k2).2.2.2.1 t -
      nu2 * polyEvalInt (d2TriplePolys k0 k1 k2).2.2.2.2 t =
    ∑ m : Fin 3 → Bool,
      (∏ i : Fin 3,
        if m i then (1 : ℝ)
        else (1 + t) ^ (match i with | ⟨0, _⟩ => k0 | ⟨1, _⟩ => k1 | ⟨2, _⟩ => k2) - 1) *
      let freeCnt := (if m 0 then 1 else 0) + (if m 1 then 1 else 0) + (if m 2 then 1 else 0)
      let im : ℝ := (1 + t) ^ freeCnt + t
      let a0 := (if m 1 then 1 else 0) + (if m 2 then 1 else 0)
      let a1 := (if m 0 then 1 else 0) + (if m 2 then 1 else 0)
      let a2 := (if m 0 then 1 else 0) + (if m 1 then 1 else 0)
      let diff (A B : ℕ) : ℝ :=
        ((if a0 = A ∧ k0 = B then (1 : ℝ) else 0) - (if a0 = B ∧ k0 = A then (1 : ℝ) else 0)) +
        ((if a1 = A ∧ k1 = B then (1 : ℝ) else 0) - (if a1 = B ∧ k1 = A then (1 : ℝ) else 0)) +
        ((if a2 = A ∧ k2 = B then (1 : ℝ) else 0) - (if a2 = B ∧ k2 = A then (1 : ℝ) else 0))
      (u * im - t - nu0 * (diff 0 1 * im) - nu1 * (diff 0 2 * im) - nu2 * (diff 1 2 * im)) := by
  -- Both sides are finite sums over the 8 triples `(m0, m1, m2) ∈ Bool^3`
  have hsum3 : ∀ f : (Fin 3 → Bool) → ℝ,
      ∑ m : Fin 3 → Bool, f m =
        ∑ m0 : Bool, ∑ m1 : Bool, ∑ m2 : Bool,
          f (fun i => match i with | ⟨0, _⟩ => m0 | ⟨1, _⟩ => m1 | ⟨2, _⟩ => m2) := by
    intro f
    let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun ⟨m0, m1, m2⟩ i => match i with | ⟨0, _⟩ => m0 | ⟨1, _⟩ => m1 | ⟨2, _⟩ => m2
        invFun := fun m => (m 0, m 1, m 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun m => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  rw [hsum3]
  unfold d2TriplePolys
  simp only [List.foldl_cons, List.foldl_nil, polyEvalInt_add, polyEvalInt_mul,
    polyEvalInt_scale, polyEvalInt_nil, polyEvalInt_d2BranchWeight, d2InteriorZ, d2InteriorZv,
    polyEvalInt_pow, Fintype.sum_bool, Fin.prod_univ_three]
  have h11 : polyEvalInt [1, 1] t = 1 + t := by simp [polyEvalInt, Finset.sum_range_succ]
  have h01 : polyEvalInt [0, 1] t = t := by simp [polyEvalInt, Finset.sum_range_succ]
  simp only [h11, h01, Bool.and_eq_true, beq_iff_eq]
  -- Now both sides are explicit 8-term sums; close by normalizing `if` casts and `ring`
  push_cast
  ring

  -- Factor 1: leaf weight sum over `L` equals `∏ i, if m i then 1 else (1 + t)^(k_i) - 1`
private theorem depth2_hleaf_factor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (B : Depth2Ball G v) (J : Finset (Fin n)) (t : ℝ) (m : Fin 3 → Bool) :
    (∑ L ∈ Finset.univ.filter (fun L : Fin 3 → Fin 2 → Bool =>
        (∀ i j, L i j = true → j ∈ availLeaves2 G B J i) ∧
        (fun i => !L i 0 && !L i 1) = m),
      t ^ (∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => L i j = true)).card)) =
    ∏ i : Fin 3,
      if m i then (1 : ℝ)
      else (1 + t) ^ (match i with
        | ⟨0, _⟩ => (availLeaves2 G B J 0).card
        | ⟨1, _⟩ => (availLeaves2 G B J 1).card
        | ⟨2, _⟩ => (availLeaves2 G B J 2).card) - 1 := by
  have hpow_prod : ∀ L : Fin 3 → Fin 2 → Bool,
      t ^ (∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => L i j = true)).card) =
      ∏ i : Fin 3, t ^ (Finset.univ.filter (fun j : Fin 2 => L i j = true)).card :=
    fun L => Finset.prod_pow_eq_pow_sum _ _ _ |>.symm
  simp_rw [hpow_prod]
  let branchSet (i : Fin 3) : Finset (Fin 2 → Bool) :=
    Finset.univ.filter (fun l : Fin 2 → Bool =>
      (∀ j, l j = true → j ∈ availLeaves2 G B J i) ∧ (!l 0 && !l 1) = m i)
  have hpi :
      Finset.univ.filter (fun L : Fin 3 → Fin 2 → Bool =>
        (∀ i j, L i j = true → j ∈ availLeaves2 G B J i) ∧
        (fun i => !L i 0 && !L i 1) = m) =
      Fintype.piFinset branchSet := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, branchSet,
      funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
    · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [hpi, sum_piFinset_prod (f := fun (_ : Fin 3) (l : Fin 2 → Bool) =>
      t ^ (Finset.univ.filter (fun j : Fin 2 => l j = true)).card)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hbranch :
      ∑ l ∈ branchSet i, t ^ (Finset.univ.filter (fun j : Fin 2 => l j = true)).card =
        if m i then (1 : ℝ) else (1 + t) ^ (availLeaves2 G B J i).card - 1 := by
    have hsum4 : ∀ f : (Fin 2 → Bool) → ℝ,
        ∑ l : Fin 2 → Bool, f l =
          f (fun j => match j with | ⟨0, _⟩ => false | ⟨1, _⟩ => false) +
          f (fun j => match j with | ⟨0, _⟩ => true  | ⟨1, _⟩ => false) +
          f (fun j => match j with | ⟨0, _⟩ => false | ⟨1, _⟩ => true) +
          f (fun j => match j with | ⟨0, _⟩ => true  | ⟨1, _⟩ => true) := by
      intro f
      let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
        { toFun := fun ⟨b0, b1⟩ j => match j with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1
          invFun := fun l => (l 0, l 1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun l => by ext j; fin_cases j <;> rfl }
      rw [← Equiv.sum_comp e]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
      ring
    dsimp only [branchSet]
    rw [Finset.sum_filter, hsum4]
    have hcardA : (availLeaves2 G B J i).card =
        (if (0 : Fin 2) ∈ availLeaves2 G B J i then 1 else 0) +
        (if (1 : Fin 2) ∈ availLeaves2 G B J i then 1 else 0) := by
      have h1 : (availLeaves2 G B J i).card =
          (Finset.univ.filter (fun j : Fin 2 => j ∈ availLeaves2 G B J i)).card := by
        congr 1; ext j; simp
      rw [h1, Finset.card_filter, Fin.sum_univ_two]
    rw [hcardA]
    by_cases h0 : (0 : Fin 2) ∈ availLeaves2 G B J i <;>
    by_cases h1 : (1 : Fin 2) ∈ availLeaves2 G B J i <;>
    cases hm_i : m i <;>
    (simp only [Fin.forall_fin_two, Finset.card_filter, Fin.sum_univ_two, h0, h1,
      Bool.false_eq_true, Bool.true_eq_false, false_implies, true_implies, Bool.not_false,
      Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and, and_true,
      and_false, ↓reduceIte, pow_zero, pow_one, zero_add, add_zero];
     try ring)
  rw [hbranch]
  fin_cases i <;> rfl

private theorem depth2_hinter_factor (t C : ℝ) (m : Fin 3 → Bool) :
    (∑ q ∈ Finset.univ.filter (fun q : Bool × (Fin 3 → Bool) =>
        (∀ i, q.1 = true → q.2 i = false) ∧ (∀ i, q.2 i = true → m i = true)),
      t ^ ((if q.1 then 1 else 0) + (Finset.univ.filter (fun i : Fin 3 => q.2 i = true)).card) *
        (C - if q.1 then (1 : ℝ) else 0)) =
    C * ((1 + t) ^ ((if m 0 then 1 else 0) + (if m 1 then 1 else 0) + (if m 2 then 1 else 0)) + t) - t := by
  let e8 : (Bool × Bool × Bool × Bool) ≃ (Bool × (Fin 3 → Bool)) :=
    { toFun := fun ⟨sv, b0, b1, b2⟩ =>
        (sv, fun i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2)
      invFun := fun ⟨sv, su⟩ => (sv, su 0, su 1, su 2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨sv, su⟩ => by ext1; rfl; ext i; fin_cases i <;> rfl }
  have hfor3 : ∀ P : Fin 3 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := fun P =>
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
  rw [Finset.sum_filter, ← Equiv.sum_comp e8]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e8, Equiv.coe_fn_mk,
    hfor3, Finset.card_filter, Fin.sum_univ_three]
  cases hm0 : m 0 <;> cases hm1 : m 1 <;> cases hm2 : m 2 <;>
    (simp only [Bool.false_eq_true, Bool.true_eq_false, false_implies, true_implies,
      and_true, and_false, ↓reduceIte, zero_add, add_zero, pow_zero, pow_one]; try ring)

set_option maxRecDepth 2048 in
/-- Local depth-2 factorization: for any `B : Depth2Ball G v` and `J ∈ outerIndepSets G (ball2Finset B)`,
the inner ball sum equals the closed-form polynomial combination for `k_i = (availLeaves2 G B J i).card`. -/
theorem depth2_local_sum_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (v : Fin n) (B : Depth2Ball G v)
    (J : Finset (Fin n)) (hJ : J ∈ outerIndepSets G (ball2Finset B))
    (t u nu0 nu1 nu2 : ℝ) :
    let k0 := (availLeaves2 G B J 0).card
    let k1 := (availLeaves2 G B J 1).card
    let k2 := (availLeaves2 G B J 2).card
    ∑ S ∈ innerIndepSets G (ball2Finset B) J,
      t ^ S.card *
        (u - (if v ∈ J ∪ S then (1 : ℝ) else 0) -
          ∑ j : Fin 3, (match j with | ⟨0, _⟩ => nu0 | ⟨1, _⟩ => nu1 | ⟨2, _⟩ => nu2) *
            ((edgeCountPair G (sideOf2 G) (J ∪ S) v (d2PairA j) (d2PairB j) : ℝ) -
             (edgeCountPair G (sideOf2 G) (J ∪ S) v (d2PairB j) (d2PairA j) : ℝ))) =
    u * polyEvalInt (d2TriplePolys k0 k1 k2).1 t -
      polyEvalInt (d2TriplePolys k0 k1 k2).2.1 t -
      nu0 * polyEvalInt (d2TriplePolys k0 k1 k2).2.2.1 t -
      nu1 * polyEvalInt (d2TriplePolys k0 k1 k2).2.2.2.1 t -
      nu2 * polyEvalInt (d2TriplePolys k0 k1 k2).2.2.2.2 t := by
  intro k0 k1 k2
  rw [d2TriplePolys_eval]
  have hJdisj : Disjoint J (ball2Finset B) := (Finset.mem_filter.mp hJ).2
  have hv_mem : v ∈ ball2Finset B := (mem_ball2Finset_iff B v).mpr (Or.inl rfl)
  have hu_mem : ∀ i : Fin 3, B.u i ∈ ball2Finset B :=
    fun i => (mem_ball2Finset_iff B _).mpr (Or.inr (Or.inl ⟨i, rfl⟩))
  have hw_mem : ∀ i j, B.w i j ∈ ball2Finset B :=
    fun i j => (mem_ball2Finset_iff B _).mpr (Or.inr (Or.inr ⟨i, j, rfl⟩))
  have hv_not_J : v ∉ J := Finset.disjoint_right.mp hJdisj hv_mem
  -- No vertex of `J` is adjacent to `v` or `B.u i` (all their neighbors lie in `ball2Finset B`)
  have hJ_nadj_v : ∀ y ∈ J, ¬ G.Adj v y := by
    intro y hy hadj
    rcases (B.adj_v_iff y).mp hadj with ⟨i, rfl⟩
    exact Finset.disjoint_left.mp hJdisj hy (hu_mem i)
  have hJ_nadj_u : ∀ i, ∀ y ∈ J, ¬ G.Adj (B.u i) y := by
    intro i y hy hadj
    rcases (B.adj_u_iff i y).mp hadj with rfl | ⟨j, rfl⟩
    · exact hv_not_J hy
    · exact Finset.disjoint_left.mp hJdisj hy (hw_mem i j)
  -- Bijection between `innerIndepSets G (ball2Finset B) J` and valid Boolean assignments
  -- `(L : Fin 3 → Fin 2 → Bool, sv : Bool, su : Fin 3 → Bool)`
  let validAssign (L : Fin 3 → Fin 2 → Bool) (sv : Bool) (su : Fin 3 → Bool) : Prop :=
    (∀ i j, L i j = true → j ∈ availLeaves2 G B J i) ∧
    (∀ i, sv = true → su i = false) ∧
    (∀ i j, su i = true → L i j = false)
  let mkSet (L : Fin 3 → Fin 2 → Bool) (sv : Bool) (su : Fin 3 → Bool) : Finset (Fin n) :=
    (if sv then {v} else ∅) ∪
    (Finset.univ.filter (fun i : Fin 3 => su i = true)).image B.u ∪
    (Finset.univ.biUnion fun i : Fin 3 =>
      (Finset.univ.filter (fun j : Fin 2 => L i j = true)).image (B.w i))
  have hmk_mem : ∀ L sv su z,
      z ∈ mkSet L sv su ↔
        (z = v ∧ sv = true) ∨
        (∃ i, z = B.u i ∧ su i = true) ∨
        (∃ i j, z = B.w i j ∧ L i j = true) := by
    intro L sv su z
    dsimp [mkSet]
    cases sv <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_union, Finset.mem_singleton,
        Finset.notMem_empty, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, false_or, and_true, and_false]
    · constructor
      · rintro (⟨i, hsu, rfl⟩ | ⟨i, j, hL, rfl⟩)
        · exact Or.inl ⟨i, rfl, hsu⟩
        · exact Or.inr ⟨i, j, rfl, hL⟩
      · rintro (⟨i, rfl, hsu⟩ | ⟨i, j, rfl, hL⟩)
        · exact Or.inl ⟨i, hsu, rfl⟩
        · exact Or.inr ⟨i, j, hL, rfl⟩
    · constructor
      · rintro ((rfl | ⟨i, hsu, rfl⟩) | ⟨i, j, hL, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i, rfl, hsu⟩)
        · exact Or.inr (Or.inr ⟨i, j, rfl, hL⟩)
      · rintro (rfl | ⟨i, rfl, hsu⟩ | ⟨i, j, rfl, hL⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨i, hsu, rfl⟩)
        · exact Or.inr ⟨i, j, hL, rfl⟩
  have hmk_v : ∀ L sv su, v ∈ mkSet L sv su ↔ sv = true := by
    intro L sv su
    rw [hmk_mem]
    constructor
    · rintro (⟨_, h⟩ | ⟨i, h, _⟩ | ⟨i, j, h, _⟩)
      · exact h
      · exact absurd h (B.v_ne_u i)
      · exact absurd h.symm (B.w_ne_v i j)
    · intro h; exact Or.inl ⟨rfl, h⟩
  have hmk_u : ∀ L sv su i, B.u i ∈ mkSet L sv su ↔ su i = true := by
    intro L sv su i
    rw [hmk_mem]
    constructor
    · rintro (⟨h, _⟩ | ⟨i', h, hsu⟩ | ⟨i', j', h, _⟩)
      · exact absurd h.symm (B.v_ne_u i)
      · rw [B.u_inj h]; exact hsu
      · exact absurd h.symm (B.w_ne_u i' j' i)
    · intro h; exact Or.inr (Or.inl ⟨i, rfl, h⟩)
  have hmk_w : ∀ L sv su i j, B.w i j ∈ mkSet L sv su ↔ L i j = true := by
    intro L sv su i j
    rw [hmk_mem]
    constructor
    · rintro (⟨h, _⟩ | ⟨i', h, _⟩ | ⟨i', j', h, hL⟩)
      · exact absurd h (B.w_ne_v i j)
      · exact absurd h (B.w_ne_u i j i')
      · rcases B.w_disj i j i' j' h with ⟨rfl, rfl⟩; exact hL
    · intro h; exact Or.inr (Or.inr ⟨i, j, rfl, h⟩)
  have hmk_card : ∀ L sv su,
      (mkSet L sv su).card =
        (if sv then 1 else 0) +
        (Finset.univ.filter (fun i : Fin 3 => su i = true)).card +
        ∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => L i j = true)).card := by
    intro L sv su
    dsimp [mkSet]
    have hd1 : Disjoint (if sv then ({v} : Finset (Fin n)) else ∅)
        ((Finset.univ.filter (fun i : Fin 3 => su i = true)).image B.u) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨i, _, rfl⟩
      cases sv
      · simp at hz1
      · simp only [ite_true, Finset.mem_singleton] at hz1
        exact B.v_ne_u i hz1.symm
    have hd2 : Disjoint
        ((if sv then ({v} : Finset (Fin n)) else ∅) ∪
          (Finset.univ.filter (fun i : Fin 3 => su i = true)).image B.u)
        (Finset.univ.biUnion fun i : Fin 3 =>
          (Finset.univ.filter (fun j : Fin 2 => L i j = true)).image (B.w i)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_biUnion.mp hz2 with ⟨i, _, hzi⟩
      rcases Finset.mem_image.mp hzi with ⟨j, _, rfl⟩
      rcases Finset.mem_union.mp hz1 with hvz | huz
      · cases sv
        · simp at hvz
        · simp only [ite_true, Finset.mem_singleton] at hvz
          exact B.w_ne_v i j hvz
      · rcases Finset.mem_image.mp huz with ⟨i', _, hEq⟩
        exact B.w_ne_u i j i' hEq.symm
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hc1 : (if sv then ({v} : Finset (Fin n)) else ∅).card = if sv then 1 else 0 := by
      cases sv <;> simp
    have hc2 : ((Finset.univ.filter (fun i : Fin 3 => su i = true)).image B.u).card =
        (Finset.univ.filter (fun i : Fin 3 => su i = true)).card :=
      Finset.card_image_of_injective _ B.u_inj
    have hc3 :
        (Finset.univ.biUnion fun i : Fin 3 =>
          (Finset.univ.filter (fun j : Fin 2 => L i j = true)).image (B.w i)).card =
        ∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => L i j = true)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (B.w_inj i)
      · intro i1 _ i2 _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨j1, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨j2, _, hEq⟩
        exact hne (B.w_disj i2 j2 i1 j1 hEq).1.symm
    rw [hc1, hc2, hc3]
  -- Side types on `(v, B.u i)` and `(B.u i, v)` for `I = J ∪ mkSet L sv su`
  have hside_vu : ∀ L sv su (i : Fin 3),
      (sideOf2 G (J ∪ mkSet L sv su) v (B.u i)).val =
        (Finset.univ.filter (fun a : Fin 3 => a ≠ i ∧ L a 0 = false ∧ L a 1 = false)).card := by
    intro L sv su i
    rw [sideOf2_val G hc _ (B.adj_v_u i)]
    refine Finset.card_bij (fun c _ => Classical.choose ((B.adj_v_iff c).mp
      ((G.mem_neighborFinset v c).mp (Finset.mem_erase.mp (Finset.mem_filter.mp ‹_›).1).2)))
      ?_ ?_ ?_
    · intro c hc_mem
      rcases Finset.mem_filter.mp hc_mem with ⟨hc_er, hc_free⟩
      rcases Finset.mem_erase.mp hc_er with ⟨hc_ne, hc_nb⟩
      have hadj : G.Adj v c := (G.mem_neighborFinset v c).mp hc_nb
      set a := Classical.choose ((B.adj_v_iff c).mp hadj)
      have ha_eq : c = B.u a := Classical.choose_spec ((B.adj_v_iff c).mp hadj)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hai => hc_ne (by rw [ha_eq, hai]), ?_, ?_⟩
      · cases hL : L a 0 with
        | false => rfl
        | true =>
          exfalso
          have hmem : B.w a 0 ∈ (G.neighborFinset c).erase v := by
            rw [Finset.mem_erase, G.mem_neighborFinset, ha_eq]
            exact ⟨B.w_ne_v a 0, B.adj_u_w a 0⟩
          exact hc_free (B.w a 0) hmem (Finset.mem_union_right J ((hmk_w L sv su a 0).mpr hL))
      · cases hL : L a 1 with
        | false => rfl
        | true =>
          exfalso
          have hmem : B.w a 1 ∈ (G.neighborFinset c).erase v := by
            rw [Finset.mem_erase, G.mem_neighborFinset, ha_eq]
            exact ⟨B.w_ne_v a 1, B.adj_u_w a 1⟩
          exact hc_free (B.w a 1) hmem (Finset.mem_union_right J ((hmk_w L sv su a 1).mpr hL))
    · intro c1 hc1 c2 hc2 hEq
      have h1 := Classical.choose_spec ((B.adj_v_iff c1).mp
        ((G.mem_neighborFinset v c1).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hc1).1).2))
      have h2 := Classical.choose_spec ((B.adj_v_iff c2).mp
        ((G.mem_neighborFinset v c2).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hc2).1).2))
      rw [h1, h2, hEq]
    · intro a ha
      rw [Finset.mem_filter] at ha
      rcases ha.2 with ⟨hne, hL0, hL1⟩
      refine ⟨B.u a, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_erase, G.mem_neighborFinset]
        refine ⟨⟨fun h => hne (B.u_inj h), B.adj_v_u a⟩, ?_⟩
        intro d hd hdI
        rw [Finset.mem_erase, G.mem_neighborFinset] at hd
        rcases (B.adj_u_iff a d).mp hd.2 with rfl | ⟨j, rfl⟩
        · exact hd.1 rfl
        · rcases Finset.mem_union.mp hdI with hdJ | hdS
          · exact Finset.disjoint_left.mp hJdisj hdJ (hw_mem a j)
          · have hLj := (hmk_w L sv su a j).mp hdS
            fin_cases j
            · simp [hL0] at hLj
            · simp [hL1] at hLj
      · have hspec := Classical.choose_spec ((B.adj_v_iff (B.u a)).mp (B.adj_v_u a))
        exact B.u_inj hspec.symm
  have hside_uv : ∀ L sv su (i : Fin 3),
      (sideOf2 G (J ∪ mkSet L sv su) (B.u i) v).val = (availLeaves2 G B J i).card := by
    intro L sv su i
    rw [sideOf2_val G hc _ (B.adj_v_u i).symm]
    refine Finset.card_bij (fun c hc => Classical.choose
      (((B.adj_u_iff i c).mp ((G.mem_neighborFinset (B.u i) c).mp
        (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).2)).resolve_left
        (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1))
      ?_ ?_ ?_
    · intro c hc_mem
      rcases Finset.mem_filter.mp hc_mem with ⟨hc_er, hc_free⟩
      rcases Finset.mem_erase.mp hc_er with ⟨hc_ne, hc_nb⟩
      have hadj : G.Adj (B.u i) c := (G.mem_neighborFinset (B.u i) c).mp hc_nb
      have hex := ((B.adj_u_iff i c).mp hadj).resolve_left hc_ne
      set j := Classical.choose hex
      have hj_eq : c = B.w i j := Classical.choose_spec hex
      rw [availLeaves2, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun y hy hadj_wy => ?_⟩
      have hmem : y ∈ (G.neighborFinset c).erase (B.u i) := by
        rw [Finset.mem_erase, G.mem_neighborFinset, hj_eq]
        exact ⟨fun h => Finset.disjoint_left.mp hJdisj hy (h ▸ hu_mem i), hadj_wy⟩
      exact hc_free y hmem (Finset.mem_union_left _ hy)
    · intro c1 hc1 c2 hc2 hEq
      have h1 := Classical.choose_spec
        (((B.adj_u_iff i c1).mp ((G.mem_neighborFinset (B.u i) c1).mp
          (Finset.mem_erase.mp (Finset.mem_filter.mp hc1).1).2)).resolve_left
          (Finset.mem_erase.mp (Finset.mem_filter.mp hc1).1).1)
      have h2 := Classical.choose_spec
        (((B.adj_u_iff i c2).mp ((G.mem_neighborFinset (B.u i) c2).mp
          (Finset.mem_erase.mp (Finset.mem_filter.mp hc2).1).2)).resolve_left
          (Finset.mem_erase.mp (Finset.mem_filter.mp hc2).1).1)
      rw [h1, h2, hEq]
    · intro j hj
      rw [availLeaves2, Finset.mem_filter] at hj
      refine ⟨B.w i j, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_erase, G.mem_neighborFinset]
        refine ⟨⟨B.w_ne_v i j, B.adj_u_w i j⟩, ?_⟩
        intro d hd hdI
        rw [Finset.mem_erase, G.mem_neighborFinset] at hd
        rcases Finset.mem_union.mp hdI with hdJ | hdS
        · exact hj.2 d hdJ hd.2
        · rcases (hmk_mem L sv su d).mp hdS with ⟨rfl, _⟩ | ⟨i', rfl, _⟩ | ⟨i', j', rfl, _⟩
          · exact B.not_adj_vw i j hd.2.symm
          · by_cases hi : i' = i
            · subst hi; exact hd.1 rfl
            · exact B.not_adj_uw_ne i' i j hi hd.2.symm
          · exact B.not_adj_ww i j i' j' hd.2
      · have hex := ((B.adj_u_iff i (B.w i j)).mp (B.adj_u_w i j)).resolve_left (B.w_ne_v i j)
        have hspec := Classical.choose_spec hex
        exact B.w_inj i hspec.symm
  -- Rewrite `edgeCountPair` in terms of `i : Fin 3`
  have hedge_eq : ∀ L sv su (A B_s : Fin 3),
      edgeCountPair G (sideOf2 G) (J ∪ mkSet L sv su) v A B_s =
        (Finset.univ.filter (fun i : Fin 3 =>
          (Finset.univ.filter (fun a : Fin 3 => a ≠ i ∧ L a 0 = false ∧ L a 1 = false)).card = A.val ∧
          (availLeaves2 G B J i).card = B_s.val)).card := by
    intro L sv su A B_s
    unfold edgeCountPair
    refine Finset.card_bij (fun z hz => Classical.choose ((B.adj_v_iff z).mp (Finset.mem_filter.mp hz).2.1))
      ?_ ?_ ?_
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨_, hadj, hs1, hs2⟩
      set i := Classical.choose ((B.adj_v_iff z).mp hadj)
      have hi_eq : z = B.u i := Classical.choose_spec ((B.adj_v_iff z).mp hadj)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [← hside_vu L sv su i, ← hi_eq, hs1]
      · rw [← hside_uv L sv su i, ← hi_eq, hs2]
    · intro z1 hz1 z2 hz2 hEq
      have h1 := Classical.choose_spec ((B.adj_v_iff z1).mp (Finset.mem_filter.mp hz1).2.1)
      have h2 := Classical.choose_spec ((B.adj_v_iff z2).mp (Finset.mem_filter.mp hz2).2.1)
      rw [h1, h2, hEq]
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨B.u i, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, B.adj_v_u i, ?_, ?_⟩
        · exact Fin.ext (by rw [hside_vu L sv su i, hi.2.1])
        · exact Fin.ext (by rw [hside_uv L sv su i, hi.2.2])
      · have hspec := Classical.choose_spec ((B.adj_v_iff (B.u i)).mp (B.adj_v_u i))
        exact B.u_inj hspec.symm
  -- Reindex `S ∈ innerIndepSets` by valid triples `(L, sv, su)`
  let validFinset : Finset ((Fin 3 → Fin 2 → Bool) × Bool × (Fin 3 → Bool)) :=
    Finset.univ.filter (fun p => validAssign p.1 p.2.1 p.2.2)
  have hbij :
      ∑ S ∈ innerIndepSets G (ball2Finset B) J,
        t ^ S.card *
          (u - (if v ∈ J ∪ S then (1 : ℝ) else 0) -
            ∑ j : Fin 3, (match j with | ⟨0, _⟩ => nu0 | ⟨1, _⟩ => nu1 | ⟨2, _⟩ => nu2) *
              ((edgeCountPair G (sideOf2 G) (J ∪ S) v (d2PairA j) (d2PairB j) : ℝ) -
               (edgeCountPair G (sideOf2 G) (J ∪ S) v (d2PairB j) (d2PairA j) : ℝ))) =
      ∑ p ∈ validFinset,
        t ^ (mkSet p.1 p.2.1 p.2.2).card *
          (u - (if p.2.1 then (1 : ℝ) else 0) -
            ∑ j : Fin 3, (match j with | ⟨0, _⟩ => nu0 | ⟨1, _⟩ => nu1 | ⟨2, _⟩ => nu2) *
              ((edgeCountPair G (sideOf2 G) (J ∪ mkSet p.1 p.2.1 p.2.2) v (d2PairA j) (d2PairB j) : ℝ) -
               (edgeCountPair G (sideOf2 G) (J ∪ mkSet p.1 p.2.1 p.2.2) v (d2PairB j) (d2PairA j) : ℝ))) := by
    symm
    refine Finset.sum_nbij'
      (fun p => mkSet p.1 p.2.1 p.2.2)
      (fun S => (fun i j => decide (B.w i j ∈ S), decide (v ∈ S), fun i => decide (B.u i ∈ S)))
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨L, sv, su⟩ hp
      rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨hLav, hsvu, hsuL⟩
      rw [innerIndepSets, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rcases (hmk_mem L sv su z).mp hz with ⟨rfl, _⟩ | ⟨i, rfl, _⟩ | ⟨i, j, rfl, _⟩
        · exact hv_mem
        · exact hu_mem i
        · exact hw_mem i j
      · intro x hx y hy hne hadj
        rcases (hmk_mem L sv su x).mp (Finset.mem_coe.mp hx) with
            ⟨rfl, hx1⟩ | ⟨i1, rfl, hx1⟩ | ⟨i1, j1, rfl, hx1⟩ <;>
        rcases (hmk_mem L sv su y).mp (Finset.mem_coe.mp hy) with
            ⟨rfl, hy1⟩ | ⟨i2, rfl, hy1⟩ | ⟨i2, j2, rfl, hy1⟩
        · exact hne rfl
        · exact Bool.false_ne_true ((hsvu i2 hx1).symm.trans hy1)
        · exact B.not_adj_vw i2 j2 hadj
        · exact Bool.false_ne_true ((hsvu i1 hy1).symm.trans hx1)
        · exact B.not_adj_uu i1 i2 hadj
        · by_cases hi : i1 = i2
          · subst hi; exact Bool.false_ne_true ((hsuL i1 j2 hx1).symm.trans hy1)
          · exact B.not_adj_uw_ne i1 i2 j2 hi hadj
        · exact B.not_adj_vw i1 j1 hadj.symm
        · by_cases hi : i2 = i1
          · subst hi; exact Bool.false_ne_true ((hsuL i2 j1 hy1).symm.trans hx1)
          · exact B.not_adj_uw_ne i2 i1 j1 hi hadj.symm
        · exact B.not_adj_ww i1 j1 i2 j2 hadj
      · intro x hx y hy hadj
        rcases (hmk_mem L sv su x).mp hx with ⟨rfl, _⟩ | ⟨i, rfl, _⟩ | ⟨i, j, rfl, hL⟩
        · exact hJ_nadj_v y hy hadj
        · exact hJ_nadj_u i y hy hadj
        · exact (Finset.mem_filter.mp (hLav i j hL)).2 y hy hadj
    · intro S hS
      rw [innerIndepSets, Finset.mem_filter, Finset.mem_powerset] at hS
      simp only [validFinset, validAssign, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · intro i j hL
        rw [decide_eq_true_eq] at hL
        rw [availLeaves2, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun y hy => hS.2.2 (B.w i j) hL y hy⟩
      · intro i hsv
        rw [decide_eq_true_eq] at hsv
        rw [decide_eq_false_iff_not]
        intro hu
        exact hS.2.1 (Finset.mem_coe.mpr hsv) (Finset.mem_coe.mpr hu) (B.v_ne_u i) (B.adj_v_u i)
      · intro i j hsu
        rw [decide_eq_true_eq] at hsu
        rw [decide_eq_false_iff_not]
        intro hw
        exact hS.2.1 (Finset.mem_coe.mpr hsu) (Finset.mem_coe.mpr hw)
          (B.w_ne_u i j i).symm (B.adj_u_w i j)
    · intro ⟨L, sv, su⟩ _
      ext
      · simp [hmk_w]
      · simp [hmk_v]
      · simp [hmk_u]
    · intro S hS
      rw [innerIndepSets, Finset.mem_filter, Finset.mem_powerset] at hS
      ext z
      rw [hmk_mem]
      simp only [decide_eq_true_eq]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨i, rfl, h⟩ | ⟨i, j, rfl, h⟩) <;> exact h
      · intro hz
        rcases (mem_ball2Finset_iff B z).mp (hS.1 hz) with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
        · exact Or.inl ⟨rfl, hz⟩
        · exact Or.inr (Or.inl ⟨i, rfl, hz⟩)
        · exact Or.inr (Or.inr ⟨i, j, rfl, hz⟩)
    · intro ⟨L, sv, su⟩ _
      have hv_iff : v ∈ J ∪ mkSet L sv su ↔ sv = true := by
        simp [hv_not_J, hmk_v]
      simp [hv_iff]
  rw [hbij]
  -- Group `validFinset` by `m : Fin 3 → Bool` where `m i = (L i 0 == false && L i 1 == false)`
  let freeVec (L : Fin 3 → Fin 2 → Bool) : Fin 3 → Bool :=
    fun i => !L i 0 && !L i 1
  -- For fixed `m`, interior `(sv, su)` choices and leaf choices `L` factor completely!
  have hgroup :
      ∑ p ∈ validFinset,
        t ^ (mkSet p.1 p.2.1 p.2.2).card *
          (u - (if p.2.1 then (1 : ℝ) else 0) -
            ∑ j : Fin 3, (match j with | ⟨0, _⟩ => nu0 | ⟨1, _⟩ => nu1 | ⟨2, _⟩ => nu2) *
              ((edgeCountPair G (sideOf2 G) (J ∪ mkSet p.1 p.2.1 p.2.2) v (d2PairA j) (d2PairB j) : ℝ) -
               (edgeCountPair G (sideOf2 G) (J ∪ mkSet p.1 p.2.1 p.2.2) v (d2PairB j) (d2PairA j) : ℝ))) =
      ∑ m : Fin 3 → Bool,
        (∑ L ∈ Finset.univ.filter (fun L : Fin 3 → Fin 2 → Bool =>
            (∀ i j, L i j = true → j ∈ availLeaves2 G B J i) ∧ freeVec L = m),
          t ^ (∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 2 => L i j = true)).card)) *
        (∑ q ∈ Finset.univ.filter (fun q : Bool × (Fin 3 → Bool) =>
            (∀ i, q.1 = true → q.2 i = false) ∧ (∀ i, q.2 i = true → m i = true)),
          t ^ ((if q.1 then 1 else 0) + (Finset.univ.filter (fun i : Fin 3 => q.2 i = true)).card) *
            let a0 := (if m 1 then 1 else 0) + (if m 2 then 1 else 0)
            let a1 := (if m 0 then 1 else 0) + (if m 2 then 1 else 0)
            let a2 := (if m 0 then 1 else 0) + (if m 1 then 1 else 0)
            let diff (A B_s : ℕ) : ℝ :=
              ((if a0 = A ∧ k0 = B_s then (1 : ℝ) else 0) - (if a0 = B_s ∧ k0 = A then (1 : ℝ) else 0)) +
              ((if a1 = A ∧ k1 = B_s then (1 : ℝ) else 0) - (if a1 = B_s ∧ k1 = A then (1 : ℝ) else 0)) +
              ((if a2 = A ∧ k2 = B_s then (1 : ℝ) else 0) - (if a2 = B_s ∧ k2 = A then (1 : ℝ) else 0))
            (u - (if q.1 then (1 : ℝ) else 0) - nu0 * diff 0 1 - nu1 * diff 0 2 - nu2 * diff 1 2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => freeVec p.1)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun p => (p.1, (p.2.1, p.2.2)))
      (fun x => (x.1, x.2.1, x.2.2))
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨L, sv, su⟩ hp
      simp only [validFinset, validAssign, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨hLav, hsvu, hsuL⟩, hm⟩
      dsimp only [freeVec] at hm
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hLav, hm⟩, ⟨hsvu, ?_⟩⟩
      intro i hsui
      have hmi := congrFun hm i
      rw [← hmi, hsuL i 0 hsui, hsuL i 1 hsui]
      rfl
    · intro ⟨L, ⟨sv, su⟩⟩ hx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hLav := hx.1.1
      have hm := hx.1.2
      have hsvu := hx.2.1
      have hsum := hx.2.2
      simp only [validFinset, validAssign, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hLav, hsvu, ?_⟩, hm⟩
      intro i j hsui
      have hmi := hsum i hsui
      rw [← hm] at hmi
      simp only [freeVec, Bool.and_eq_true, Bool.not_eq_true'] at hmi
      fin_cases j
      · exact hmi.1
      · exact hmi.2
    · intro ⟨_, _, _⟩ _; rfl
    · intro ⟨_, ⟨_, _⟩⟩ _; rfl
    · intro ⟨L, sv, su⟩ hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      have hm : freeVec L = m := hp.2
      rw [hmk_card L sv su, pow_add]
      have hdiff_eq : ∀ (A B_s : Fin 3),
          ((edgeCountPair G (sideOf2 G) (J ∪ mkSet L sv su) v A B_s : ℝ) -
           (edgeCountPair G (sideOf2 G) (J ∪ mkSet L sv su) v B_s A : ℝ)) =
          let a0 := (if m 1 then 1 else 0) + (if m 2 then 1 else 0)
          let a1 := (if m 0 then 1 else 0) + (if m 2 then 1 else 0)
          let a2 := (if m 0 then 1 else 0) + (if m 1 then 1 else 0)
          ((if a0 = A.val ∧ k0 = B_s.val then (1 : ℝ) else 0) -
           (if a0 = B_s.val ∧ k0 = A.val then (1 : ℝ) else 0)) +
          ((if a1 = A.val ∧ k1 = B_s.val then (1 : ℝ) else 0) -
           (if a1 = B_s.val ∧ k1 = A.val then (1 : ℝ) else 0)) +
          ((if a2 = A.val ∧ k2 = B_s.val then (1 : ℝ) else 0) -
           (if a2 = B_s.val ∧ k2 = A.val then (1 : ℝ) else 0)) := by
        intro A B_s
        rw [hedge_eq L sv su A B_s, hedge_eq L sv su B_s A]
        have hm_iff : ∀ a : Fin 3, (L a 0 = false ∧ L a 1 = false) ↔ m a = true := by
          intro a
          have := congrFun hm a
          dsimp only [freeVec] at this
          rw [← this]
          cases L a 0 <;> cases L a 1 <;> decide
        have hcard_a : ∀ i : Fin 3,
            (Finset.univ.filter (fun a : Fin 3 => a ≠ i ∧ L a 0 = false ∧ L a 1 = false)).card =
              match i with
              | ⟨0, _⟩ => (if m 1 then 1 else 0) + (if m 2 then 1 else 0)
              | ⟨1, _⟩ => (if m 0 then 1 else 0) + (if m 2 then 1 else 0)
              | ⟨2, _⟩ => (if m 0 then 1 else 0) + (if m 1 then 1 else 0) := by
          intro i
          simp_rw [hm_iff]
          fin_cases i <;>
            (rw [Finset.card_filter, Fin.sum_univ_three]; simp [Fin.ext_iff])
        simp_rw [hcard_a]
        simp only [Finset.card_filter, Fin.sum_univ_three, Nat.cast_add, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero]
        dsimp [k0, k1, k2]
        ring
      have hsum_j :
          (∑ j : Fin 3, (match j with | ⟨0, _⟩ => nu0 | ⟨1, _⟩ => nu1 | ⟨2, _⟩ => nu2) *
            ((edgeCountPair G (sideOf2 G) (J ∪ mkSet L sv su) v (d2PairA j) (d2PairB j) : ℝ) -
             (edgeCountPair G (sideOf2 G) (J ∪ mkSet L sv su) v (d2PairB j) (d2PairA j) : ℝ))) =
          nu0 * ((edgeCountPair G (sideOf2 G) (J ∪ mkSet L sv su) v 0 1 : ℝ) -
                 (edgeCountPair G (sideOf2 G) (J ∪ mkSet L sv su) v 1 0 : ℝ)) +
          nu1 * ((edgeCountPair G (sideOf2 G) (J ∪ mkSet L sv su) v 0 2 : ℝ) -
                 (edgeCountPair G (sideOf2 G) (J ∪ mkSet L sv su) v 2 0 : ℝ)) +
          nu2 * ((edgeCountPair G (sideOf2 G) (J ∪ mkSet L sv su) v 1 2 : ℝ) -
                 (edgeCountPair G (sideOf2 G) (J ∪ mkSet L sv su) v 2 1 : ℝ)) := by
        rw [Fin.sum_univ_three]; rfl
      rw [hsum_j, hdiff_eq 0 1, hdiff_eq 0 2, hdiff_eq 1 2]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
  rw [hgroup]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hleaf := depth2_hleaf_factor G v B J t m
  have hinter :
      (∑ q ∈ Finset.univ.filter (fun q : Bool × (Fin 3 → Bool) =>
          (∀ i, q.1 = true → q.2 i = false) ∧ (∀ i, q.2 i = true → m i = true)),
        t ^ ((if q.1 then 1 else 0) + (Finset.univ.filter (fun i : Fin 3 => q.2 i = true)).card) *
          let a0 := (if m 1 then 1 else 0) + (if m 2 then 1 else 0)
          let a1 := (if m 0 then 1 else 0) + (if m 2 then 1 else 0)
          let a2 := (if m 0 then 1 else 0) + (if m 1 then 1 else 0)
          let diff (A B_s : ℕ) : ℝ :=
            ((if a0 = A ∧ k0 = B_s then (1 : ℝ) else 0) - (if a0 = B_s ∧ k0 = A then (1 : ℝ) else 0)) +
            ((if a1 = A ∧ k1 = B_s then (1 : ℝ) else 0) - (if a1 = B_s ∧ k1 = A then (1 : ℝ) else 0)) +
            ((if a2 = A ∧ k2 = B_s then (1 : ℝ) else 0) - (if a2 = B_s ∧ k2 = A then (1 : ℝ) else 0))
          (u - (if q.1 then (1 : ℝ) else 0) - nu0 * diff 0 1 - nu1 * diff 0 2 - nu2 * diff 1 2)) =
      let freeCnt := (if m 0 then 1 else 0) + (if m 1 then 1 else 0) + (if m 2 then 1 else 0)
      let im : ℝ := (1 + t) ^ freeCnt + t
      let a0 := (if m 1 then 1 else 0) + (if m 2 then 1 else 0)
      let a1 := (if m 0 then 1 else 0) + (if m 2 then 1 else 0)
      let a2 := (if m 0 then 1 else 0) + (if m 1 then 1 else 0)
      let diff (A B_s : ℕ) : ℝ :=
        ((if a0 = A ∧ k0 = B_s then (1 : ℝ) else 0) - (if a0 = B_s ∧ k0 = A then (1 : ℝ) else 0)) +
        ((if a1 = A ∧ k1 = B_s then (1 : ℝ) else 0) - (if a1 = B_s ∧ k1 = A then (1 : ℝ) else 0)) +
        ((if a2 = A ∧ k2 = B_s then (1 : ℝ) else 0) - (if a2 = B_s ∧ k2 = A then (1 : ℝ) else 0))
      (u * im - t - nu0 * (diff 0 1 * im) - nu1 * (diff 0 2 * im) - nu2 * (diff 1 2 * im)) := by
    let a0 := (if m 1 then 1 else 0) + (if m 2 then 1 else 0)
    let a1 := (if m 0 then 1 else 0) + (if m 2 then 1 else 0)
    let a2 := (if m 0 then 1 else 0) + (if m 1 then 1 else 0)
    let diff (A B_s : ℕ) : ℝ :=
      ((if a0 = A ∧ k0 = B_s then (1 : ℝ) else 0) - (if a0 = B_s ∧ k0 = A then (1 : ℝ) else 0)) +
      ((if a1 = A ∧ k1 = B_s then (1 : ℝ) else 0) - (if a1 = B_s ∧ k1 = A then (1 : ℝ) else 0)) +
      ((if a2 = A ∧ k2 = B_s then (1 : ℝ) else 0) - (if a2 = B_s ∧ k2 = A then (1 : ℝ) else 0))
    let C : ℝ := u - nu0 * diff 0 1 - nu1 * diff 0 2 - nu2 * diff 1 2
    have hcongr :
        (∑ q ∈ Finset.univ.filter (fun q : Bool × (Fin 3 → Bool) =>
            (∀ i, q.1 = true → q.2 i = false) ∧ (∀ i, q.2 i = true → m i = true)),
          t ^ ((if q.1 then 1 else 0) + (Finset.univ.filter (fun i : Fin 3 => q.2 i = true)).card) *
            (u - (if q.1 then (1 : ℝ) else 0) - nu0 * diff 0 1 - nu1 * diff 0 2 - nu2 * diff 1 2)) =
        ∑ q ∈ Finset.univ.filter (fun q : Bool × (Fin 3 → Bool) =>
            (∀ i, q.1 = true → q.2 i = false) ∧ (∀ i, q.2 i = true → m i = true)),
          t ^ ((if q.1 then 1 else 0) + (Finset.univ.filter (fun i : Fin 3 => q.2 i = true)).card) *
            (C - if q.1 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun q _ => by dsimp [C]; ring
    change _ = _
    rw [hcongr, depth2_hinter_factor t C m]
    dsimp [C]
    ring
  rw [hleaf, hinter]

/-- Self-contained pure-kernel head bound on `[0, 1/32]` for every nonempty finite cubic graph of girth `≥ 6`:
`Real.log (indepPoly G (1/32)) / n ≤ ∑_{p=0}^6 (d2HeadU[p+1] / d2Scale) * (1/32)^(p+1) / (p+1)`. -/
theorem girthSix_head_bound {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.IsRegularOfDegree 3) (hg : (6 : ℕ∞) ≤ G.egirth) :
    Real.log (indepPoly G ((1 : ℝ) / 32)) / (n : ℝ) ≤
      ∑ p : Fin 7,
        ((polyAt d2HeadU (p.val + 1) : ℝ) / (d2Scale : ℝ)) *
          ((1 : ℝ) / 32) ^ (p.val + 1) / (p.val + 1 : ℝ) := by
  refine log_indepPoly_head_le hn G (by norm_num)
    (fun p : Fin 7 => (polyAt d2HeadU (p.val + 1) : ℝ) / (d2Scale : ℝ)) ?_
  intro t ht
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have ht1 : t ≤ (1 : ℝ) / 32 := le_of_lt ht.2
  let B (v : Fin n) : Depth2Ball G v := buildDepth2Ball G hc hg v
  let uVal : ℝ := polyEvalInt d2HeadU t / (d2Scale : ℝ)
  let nuVal : Fin 3 → ℝ
    | ⟨0, _⟩ => polyEvalInt d2HeadNu0 t / (d2Scale : ℝ)
    | ⟨1, _⟩ => polyEvalInt d2HeadNu1 t / (d2Scale : ℝ)
    | ⟨2, _⟩ => polyEvalInt d2HeadNu2 t / (d2Scale : ℝ)
  have huEq : t * ∑ p : Fin 7, ((polyAt d2HeadU (p.val + 1) : ℝ) / (d2Scale : ℝ)) * t ^ p.val = uVal := by
    dsimp [uVal]
    have hU : polyEvalInt d2HeadU t =
        t * ∑ p : Fin 7, (polyAt d2HeadU (p.val + 1) : ℝ) * t ^ p.val := by
      rw [polyEvalInt_eq_sum d2HeadU 7 (by decide)]
      rw [Finset.sum_range_succ', Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun k => t * ((polyAt d2HeadU (k + 1) : ℝ) * t ^ k))]
      have h0 : polyAt d2HeadU 0 = 0 := by decide
      rw [h0]
      simp only [Int.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun p _ => by rw [pow_succ']; ring
    rw [hU, div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [huEq]
  refine weak_duality_from_local_ball G (sideOf2 G) d2PairA d2PairB
    (fun v => ball2Finset (B v)) ht0 uVal nuVal ?_
  intro v J hJ
  have hloc := depth2_local_sum_eq G hc v (B v) J hJ t
    uVal (nuVal 0) (nuVal 1) (nuVal 2)
  have hmatch :
      ∑ S ∈ innerIndepSets G (ball2Finset (B v)) J,
        t ^ S.card *
          (uVal - (if v ∈ J ∪ S then (1 : ℝ) else 0) -
            ∑ j : Fin 3, nuVal j *
              ((edgeCountPair G (sideOf2 G) (J ∪ S) v (d2PairA j) (d2PairB j) : ℝ) -
               (edgeCountPair G (sideOf2 G) (J ∪ S) v (d2PairB j) (d2PairA j) : ℝ))) =
      polyEvalInt (d2SlackPoly (availLeaves2 G (B v) J 0).card
        (availLeaves2 G (B v) J 1).card (availLeaves2 G (B v) J 2).card) t / (d2Scale : ℝ) := by
    have hnu_sum :
        ∑ S ∈ innerIndepSets G (ball2Finset (B v)) J,
          t ^ S.card *
            (uVal - (if v ∈ J ∪ S then (1 : ℝ) else 0) -
              ∑ j : Fin 3, nuVal j *
                ((edgeCountPair G (sideOf2 G) (J ∪ S) v (d2PairA j) (d2PairB j) : ℝ) -
                 (edgeCountPair G (sideOf2 G) (J ∪ S) v (d2PairB j) (d2PairA j) : ℝ))) =
        ∑ S ∈ innerIndepSets G (ball2Finset (B v)) J,
          t ^ S.card *
            (uVal - (if v ∈ J ∪ S then (1 : ℝ) else 0) -
              ∑ j : Fin 3, (match j with | ⟨0, _⟩ => nuVal 0 | ⟨1, _⟩ => nuVal 1 | ⟨2, _⟩ => nuVal 2) *
                ((edgeCountPair G (sideOf2 G) (J ∪ S) v (d2PairA j) (d2PairB j) : ℝ) -
                 (edgeCountPair G (sideOf2 G) (J ∪ S) v (d2PairB j) (d2PairA j) : ℝ))) :=
      Finset.sum_congr rfl fun S _ => by congr 2
    rw [hnu_sum, hloc]
    dsimp [d2SlackPoly, uVal, nuVal]
    simp only [polyEvalInt_sub, polyEvalInt_mul, polyEvalInt_scale]
    have hsc : (d2Scale : ℝ) ≠ 0 := by norm_num [d2Scale]
    field_simp [hsc]
  rw [hmatch]
  have hk_lt : ∀ i : Fin 3, (availLeaves2 G (B v) J i).card < 3 := by
    intro i
    calc
      (availLeaves2 G (B v) J i).card ≤ (Finset.univ : Finset (Fin 2)).card :=
        Finset.card_filter_le _ _
      _ = 2 := by simp
      _ < 3 := by decide
  exact div_nonneg
    (d2SlackPoly_nonneg _ _ _ (hk_lt 0) (hk_lt 1) (hk_lt 2) ht0 ht1)
    (by norm_num [d2Scale])

end CubicGirth
