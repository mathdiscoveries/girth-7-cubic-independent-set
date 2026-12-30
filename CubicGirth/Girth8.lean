module

public import CubicGirth.Girth8Cert
public import CubicGirth.Girth8Slice0
public import CubicGirth.Girth8Slice1
public import CubicGirth.Girth8Slice2
public import CubicGirth.Girth8Slice3

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

theorem g8All56_ok :
    g8SortedTriples.all (fun t => checkG8TripleAll13 t.1 t.2.1 t.2.2) = true := by
  have hsplit : g8SortedTriples =
      g8SortedTriples.take 14 ++ (g8SortedTriples.drop 14).take 14 ++
      (g8SortedTriples.drop 28).take 14 ++ g8SortedTriples.drop 42 := by decide
  rw [hsplit, List.all_append, List.all_append, List.all_append,
      g8Slice0_ok, g8Slice1_ok, g8Slice2_ok, g8Slice3_ok]
  rfl

/-! ## Pure-kernel proof of `girthEightBound` (Theorem 3)

Connects `CubicGirth.depth3_local_sum_eq` (with empty leaf-edge graph `E = ∅` from
`Depth3Ball.not_adj_xx_of_girth8`) to the 56-row closed form `g8RowOfTriple`, proves symmetry
under branch permutations so every triple `(s0, s1, s2)` reduces to `g8SortedTriples`, applies
the 13-interval zero-bisection Bernstein certificates from `Girth8Cert.lean`, telescopes via
`log_indepPoly_interval_deg4_le` + `girthSix_head_bound`, and bounds all logarithms via
`CubicGirth.log_div_bounds`.
-/

/-! ### Helper lemmas connecting `List.foldl`, `atanhRat`, and `g8RowOfTriple` -/

private theorem foldl_range_add_eq_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) (init : α) :
    (List.range n).foldl (fun acc m => acc + f m) init = init + ∑ m ∈ Finset.range n, f m := by
  induction n generalizing init with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ, add_assoc]

theorem atanhRat_cast (K : ℕ) (y : ℚ) :
    ((atanhRat K y : ℚ) : ℝ) = atanhLogSum K (y : ℝ) := by
  unfold atanhRat atanhLogSum
  rw [foldl_range_add_eq_sum, zero_add]
  push_cast
  rfl

theorem logDivLoRat_le_log (K p q : ℕ) (hq : 0 < q) (hpq : q ≤ p) :
    ((logDivLoRat K p q : ℚ) : ℝ) ≤ Real.log ((p : ℝ) / (q : ℝ)) := by
  unfold logDivLoRat
  rw [atanhRat_cast]
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqR : (q : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hpq
  have h := (log_div_bounds K hqR hpqR).1
  simpa [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast] using h

theorem log_le_logDivHiRat (K p q : ℕ) (hq : 0 < q) (hpq : q ≤ p) :
    Real.log ((p : ℝ) / (q : ℝ)) ≤ ((logDivHiRat K p q : ℚ) : ℝ) := by
  unfold logDivHiRat
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqR : (q : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hpq
  have h := (log_div_bounds K hqR hpqR).2
  dsimp only at h ⊢
  rw [Rat.cast_add, atanhRat_cast]
  simpa [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using h

/-- Exact lower bound `(fhLowerRat : ℝ) ≤ Real.log 476187 / 30`. -/
theorem fhLowerRat_le_log_tutteCoxeter :
    ((fhLowerRat : ℚ) : ℝ) ≤ Real.log 476187 / 30 := by
  unfold fhLowerRat
  push_cast
  have hlog2 : ((logDivLoRat 10 2 1 : ℚ) : ℝ) ≤ Real.log 2 := by
    have := logDivLoRat_le_log 10 2 1 (by decide) (by decide)
    simpa using this
  have hlogrem : Real.log ((524288 : ℝ) / (476187 : ℝ)) ≤ ((logDivHiRat 4 524288 476187 : ℚ) : ℝ) :=
    log_le_logDivHiRat 4 524288 476187 (by decide) (by decide)
  have hsplit : Real.log (476187 : ℝ) = 19 * Real.log 2 - Real.log ((524288 : ℝ) / (476187 : ℝ)) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have hpow : Real.log (524288 : ℝ) = 19 * Real.log 2 := by
      have h524 : (524288 : ℝ) = (2 : ℝ) ^ (19 : ℕ) := by norm_num
      rw [h524, Real.log_pow]
      norm_num
    linarith
  linarith

/-! ### Closed-form evaluation and symmetry of `g8RowOfTriple` -/

/-- Branch-level evaluation of `g8BranchWeight`. -/
theorem polyEvalInt_g8BranchWeight (s : Fin 6) (m : ℕ) (t : ℝ) :
    polyEvalInt (g8BranchWeight s m) t =
      let p := sidePair s
      match m with
      | 2 => 1
      | 1 => ((1 + t) ^ p.1 - 1) + ((1 + t) ^ p.2 - 1)
      | _ => ((1 + t) ^ p.1 - 1) * ((1 + t) ^ p.2 - 1) := by
  have h11 : polyEvalInt [1, 1] t = 1 + t := by simp [polyEvalInt, Finset.sum_range_succ]
  have h1 : polyEvalInt [1] t = 1 := by simp [polyEvalInt]
  unfold g8BranchWeight
  cases m with
  | zero =>
    simp only [polyEvalInt_mul, polyEvalInt_sub, polyEvalInt_pow, h11, h1]
  | succ m' =>
    cases m' with
    | zero =>
      simp only [polyEvalInt_add, polyEvalInt_sub, polyEvalInt_pow, h11, h1]
    | succ m'' =>
      cases m'' with
      | zero => simp [polyEvalInt]
      | succ _ =>
        simp only [polyEvalInt_mul, polyEvalInt_sub, polyEvalInt_pow, h11, h1]

/-- One summand for fixed `m : Fin 3 → Fin 3` in the real evaluation of `g8RowOfTriple`. -/
def g8TermEval (s0 s1 s2 : Fin 6) (t u : ℝ) (nu : Fin 15 → ℝ) (m : Fin 3 → Fin 3) : ℝ :=
  (polyEvalInt (g8BranchWeight s0 (m 0).val) t *
   polyEvalInt (g8BranchWeight s1 (m 1).val) t *
   polyEvalInt (g8BranchWeight s2 (m 2).val) t) *
  let im := polyEvalInt (d3InteriorI (m 0).val (m 1).val (m 2).val) t
  let iv := polyEvalInt (d3InteriorIv (m 0).val (m 1).val (m 2).val) t
  let a0 := pairCode (m 1).val (m 2).val
  let a1 := pairCode (m 0).val (m 2).val
  let a2 := pairCode (m 0).val (m 1).val
  let diff (j : Fin 15) : ℝ :=
    ((if a0 = d3PairA j ∧ s0 = d3PairB j then (1 : ℝ) else 0) -
     (if a0 = d3PairB j ∧ s0 = d3PairA j then (1 : ℝ) else 0)) +
    ((if a1 = d3PairA j ∧ s1 = d3PairB j then (1 : ℝ) else 0) -
     (if a1 = d3PairB j ∧ s1 = d3PairA j then (1 : ℝ) else 0)) +
    ((if a2 = d3PairA j ∧ s2 = d3PairB j then (1 : ℝ) else 0) -
     (if a2 = d3PairB j ∧ s2 = d3PairA j then (1 : ℝ) else 0))
  (u * im - iv - (∑ j : Fin 15, nu j * diff j) * im)

private theorem polyEvalInt_g8BWFast (s : Fin 6) (m : Fin 3) (t : ℝ) :
    polyEvalInt (g8BWFast s m.val) t = polyEvalInt (g8BranchWeight s m.val) t := by
  rw [polyEvalInt_g8BranchWeight]
  fin_cases s <;> fin_cases m <;>
    (simp [g8BWFast, sidePair, polyEvalInt, Finset.sum_range_succ]; try ring)

private theorem polyEvalInt_d3IntIvFast8 (m0 m1 m2 : Fin 3) (t : ℝ) :
    polyEvalInt (d3IntIvFast8 m0.val m1.val m2.val) t = polyEvalInt (d3InteriorIv m0.val m1.val m2.val) t := by
  have heq : ∀ a b c : Fin 3,
      ∀ k ∈ Finset.range 9, polyAt (d3IntIvFast8 a.val b.val c.val) k =
        polyAt (d3InteriorIv a.val b.val c.val) k := by decide
  have hlen1 : (d3IntIvFast8 m0.val m1.val m2.val).length ≤ 9 := by
    have : ∀ a b c : Fin 3, (d3IntIvFast8 a.val b.val c.val).length ≤ 9 := by decide
    exact this m0 m1 m2
  have hlen2 : (d3InteriorIv m0.val m1.val m2.val).length ≤ 9 := by
    have : ∀ a b c : Fin 3, (d3InteriorIv a.val b.val c.val).length ≤ 9 := by decide
    exact this m0 m1 m2
  rw [polyEvalInt_eq_sum _ 8 hlen1, polyEvalInt_eq_sum _ 8 hlen2]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [heq m0 m1 m2 k hk]

private theorem polyEvalInt_d3IntIFast8 (m0 m1 m2 : Fin 3) (t : ℝ) :
    polyEvalInt (d3IntIFast8 m0.val m1.val m2.val) t = polyEvalInt (d3InteriorI m0.val m1.val m2.val) t := by
  have heq : ∀ a b c : Fin 3,
      ∀ k ∈ Finset.range 10, polyAt (d3IntIFast8 a.val b.val c.val) k =
        polyAt (d3InteriorI a.val b.val c.val) k := by decide
  have hlen1 : (d3IntIFast8 m0.val m1.val m2.val).length ≤ 10 := by
    have : ∀ a b c : Fin 3, (d3IntIFast8 a.val b.val c.val).length ≤ 10 := by decide
    exact this m0 m1 m2
  have hlen2 : (d3InteriorI m0.val m1.val m2.val).length ≤ 10 := by
    have : ∀ a b c : Fin 3, (d3InteriorI a.val b.val c.val).length ≤ 10 := by decide
    exact this m0 m1 m2
  rw [polyEvalInt_eq_sum _ 9 hlen1, polyEvalInt_eq_sum _ 9 hlen2]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [heq m0 m1 m2 k hk]

private def g8RowEvalReal (r : G8Row) (t u : ℝ) (nu : Fin 15 → ℝ) : ℝ :=
  u * polyEvalInt r.pZ t - polyEvalInt r.pZv t -
    ∑ j : Fin 15, nu j * polyEvalInt (r.getD j) t

private theorem g8RowEvalReal_default (t u : ℝ) (nu : Fin 15 → ℝ) :
    g8RowEvalReal {} t u nu = 0 := by
  unfold g8RowEvalReal
  have hD : ∀ j : Fin 15, polyEvalInt (({} : G8Row).getD j) t = 0 := by
    intro j; fin_cases j <;> simp [G8Row.getD, polyEvalInt]
  simp only [hD, mul_zero, Finset.sum_const_zero, sub_zero]
  simp [polyEvalInt]

private theorem polyEvalInt_g8RowSlack (cert : Deg4IntervalCert) (r : G8Row) (t : ℝ)
    (hD : (0 : ℝ) < (cert.D : ℝ)) :
    polyEvalInt (g8RowSlack cert r) t =
      (cert.D : ℝ) * g8RowEvalReal r t (polyEvalInt cert.u t / (cert.D : ℝ))
        (fun j => polyEvalInt (cert.nu.getD j.val []) t / (cert.D : ℝ)) := by
  have hstep : ∀ (acc p : List ℤ) (j : ℕ),
      polyEvalInt (if p.isEmpty then acc else polySub acc (polyMul (cert.nu.getD j []) p)) t =
      polyEvalInt acc t - polyEvalInt (cert.nu.getD j []) t * polyEvalInt p t := by
    intro acc p j
    by_cases hp : p.isEmpty = true
    · rw [List.isEmpty_iff.mp hp]; simp only [List.isEmpty_nil, ↓reduceIte, polyEvalInt_nil]; ring
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, polyEvalInt_sub, polyEvalInt_mul]
  unfold g8RowSlack g8RowEvalReal
  dsimp only
  repeat rw [hstep]
  rw [polyEvalInt_sub, polyEvalInt_mul, polyEvalInt_scale]
  have hDne : (cert.D : ℝ) ≠ 0 := ne_of_gt hD
  have hsum15 :
      ∑ j : Fin 15, (polyEvalInt (cert.nu.getD j.val []) t / (cert.D : ℝ)) *
        polyEvalInt (r.getD j) t =
      (polyEvalInt (cert.nu.getD 0  []) t * polyEvalInt r.d0  t +
       polyEvalInt (cert.nu.getD 1  []) t * polyEvalInt r.d1  t +
       polyEvalInt (cert.nu.getD 2  []) t * polyEvalInt r.d2  t +
       polyEvalInt (cert.nu.getD 3  []) t * polyEvalInt r.d3  t +
       polyEvalInt (cert.nu.getD 4  []) t * polyEvalInt r.d4  t +
       polyEvalInt (cert.nu.getD 5  []) t * polyEvalInt r.d5  t +
       polyEvalInt (cert.nu.getD 6  []) t * polyEvalInt r.d6  t +
       polyEvalInt (cert.nu.getD 7  []) t * polyEvalInt r.d7  t +
       polyEvalInt (cert.nu.getD 8  []) t * polyEvalInt r.d8  t +
       polyEvalInt (cert.nu.getD 9  []) t * polyEvalInt r.d9  t +
       polyEvalInt (cert.nu.getD 10 []) t * polyEvalInt r.d10 t +
       polyEvalInt (cert.nu.getD 11 []) t * polyEvalInt r.d11 t +
       polyEvalInt (cert.nu.getD 12 []) t * polyEvalInt r.d12 t +
       polyEvalInt (cert.nu.getD 13 []) t * polyEvalInt r.d13 t +
       polyEvalInt (cert.nu.getD 14 []) t * polyEvalInt r.d14 t) / (cert.D : ℝ) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, G8Row.getD, Fin.val_zero,
      Fin.val_succ]
    field_simp [hDne]
    ring
  rw [hsum15]
  field_simp [hDne]
  ring

private theorem g8RowEvalReal_addSideDiff (r : G8Row) (a b : Fin 6) (p : List ℤ)
    (t u : ℝ) (nu : Fin 15 → ℝ) :
    g8RowEvalReal (r.addSideDiff a b p) t u nu =
      g8RowEvalReal r t u nu -
        (∑ j : Fin 15, nu j *
          ((if a = d3PairA j ∧ b = d3PairB j then (1 : ℝ) else 0) -
           (if a = d3PairB j ∧ b = d3PairA j then (1 : ℝ) else 0))) * polyEvalInt p t := by
  have hneq : ∀ x : Fin 15, d3PairA x ≠ d3PairB x := by decide
  have hinj : ∀ x y : Fin 15, x ≠ y → ¬(d3PairA x = d3PairA y ∧ d3PairB x = d3PairB y) := by decide
  have hrev : ∀ x y : Fin 15, ¬(d3PairA x = d3PairB y ∧ d3PairB x = d3PairA y) := by decide
  have hsum_upd : ∀ (k : Fin 15) (q : List ℤ) (r' : G8Row),
      r'.pZ = r.pZ → r'.pZv = r.pZv →
      (∀ j : Fin 15, r'.getD j = if j = k then q else r.getD j) →
      g8RowEvalReal r' t u nu =
        g8RowEvalReal r t u nu - nu k * (polyEvalInt q t - polyEvalInt (r.getD k) t) := by
    intro k q r' hZ hZv hD
    unfold g8RowEvalReal
    rw [hZ, hZv]
    have hdiff :
        (∑ j : Fin 15, nu j * polyEvalInt (r'.getD j) t) -
        (∑ j : Fin 15, nu j * polyEvalInt (r.getD j) t) =
        nu k * (polyEvalInt q t - polyEvalInt (r.getD k) t) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · rw [hD k]; simp only [↓reduceIte]; ring
      · intro j _ hj; rw [hD j]; simp only [hj, ↓reduceIte]; ring
      · intro hk; exact absurd (Finset.mem_univ k) hk
    linarith
  have hsum_add : ∀ (k : Fin 15) (r' : G8Row),
      r'.pZ = r.pZ → r'.pZv = r.pZv →
      (∀ j : Fin 15, r'.getD j = if j = k then polyAdd (r.getD k) p else r.getD j) →
      a = d3PairA k → b = d3PairB k →
      g8RowEvalReal r' t u nu =
        g8RowEvalReal r t u nu -
          (∑ j : Fin 15, nu j *
            ((if a = d3PairA j ∧ b = d3PairB j then (1 : ℝ) else 0) -
             (if a = d3PairB j ∧ b = d3PairA j then (1 : ℝ) else 0))) * polyEvalInt p t := by
    intro k r' hZ hZv hD ha hb
    rw [hsum_upd k _ r' hZ hZv hD, polyEvalInt_add]
    have hs : (∑ j : Fin 15, nu j *
        ((if a = d3PairA j ∧ b = d3PairB j then (1 : ℝ) else 0) -
         (if a = d3PairB j ∧ b = d3PairA j then (1 : ℝ) else 0))) = nu k := by
      rw [Finset.sum_eq_single k]
      · have hno : ¬(d3PairA k = d3PairB k ∧ d3PairB k = d3PairA k) := fun h => hneq k h.1
        rw [ha, hb]; simp [hno]
      · intro j _ hj
        rw [ha, hb]; simp [hinj k j hj.symm, hrev k j]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hs]; ring
  have hsum_sub : ∀ (k : Fin 15) (r' : G8Row),
      r'.pZ = r.pZ → r'.pZv = r.pZv →
      (∀ j : Fin 15, r'.getD j = if j = k then polySub (r.getD k) p else r.getD j) →
      a = d3PairB k → b = d3PairA k →
      g8RowEvalReal r' t u nu =
        g8RowEvalReal r t u nu -
          (∑ j : Fin 15, nu j *
            ((if a = d3PairA j ∧ b = d3PairB j then (1 : ℝ) else 0) -
             (if a = d3PairB j ∧ b = d3PairA j then (1 : ℝ) else 0))) * polyEvalInt p t := by
    intro k r' hZ hZv hD ha hb
    rw [hsum_upd k _ r' hZ hZv hD, polyEvalInt_sub]
    have hs : (∑ j : Fin 15, nu j *
        ((if a = d3PairA j ∧ b = d3PairB j then (1 : ℝ) else 0) -
         (if a = d3PairB j ∧ b = d3PairA j then (1 : ℝ) else 0))) = -nu k := by
      rw [Finset.sum_eq_single k]
      · have hno : ¬(d3PairB k = d3PairA k ∧ d3PairA k = d3PairB k) := fun h => hneq k h.2
        rw [ha, hb]; simp [hno]
      · intro j _ hj
        have h1 : ¬(d3PairB k = d3PairA j ∧ d3PairA k = d3PairB j) := fun h => hrev k j ⟨h.2, h.1⟩
        have h2 : ¬(d3PairB k = d3PairB j ∧ d3PairA k = d3PairA j) := fun h => hinj k j hj.symm ⟨h.2, h.1⟩
        rw [ha, hb]; simp [h1, h2]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hs]; ring
  have hsum_eq : a = b →
      g8RowEvalReal r t u nu =
        g8RowEvalReal r t u nu -
          (∑ j : Fin 15, nu j *
            ((if a = d3PairA j ∧ b = d3PairB j then (1 : ℝ) else 0) -
             (if a = d3PairB j ∧ b = d3PairA j then (1 : ℝ) else 0))) * polyEvalInt p t := by
    intro hab
    subst hab
    have hs : (∑ j : Fin 15, nu j *
        ((if a = d3PairA j ∧ a = d3PairB j then (1 : ℝ) else 0) -
         (if a = d3PairB j ∧ a = d3PairA j then (1 : ℝ) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : ¬(a = d3PairA j ∧ a = d3PairB j) := fun h => hneq j (h.1.symm.trans h.2)
      have h2 : ¬(a = d3PairB j ∧ a = d3PairA j) := fun h => hneq j (h.2.symm.trans h.1)
      simp [h1, h2]
    rw [hs]; ring
  fin_cases a <;> fin_cases b
  · exact hsum_eq rfl
  · exact hsum_add 0  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_add 1  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_add 2  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_add 3  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_add 4  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 0  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_eq rfl
  · exact hsum_add 5  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_add 6  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_add 7  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_add 8  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 1  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 5  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_eq rfl
  · exact hsum_add 9  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_add 10 _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_add 11 _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 2  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 6  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 9  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_eq rfl
  · exact hsum_add 12 _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_add 13 _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 3  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 7  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 10 _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 12 _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_eq rfl
  · exact hsum_add 14 _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 4  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 8  _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 11 _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 13 _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_sub 14 _ rfl rfl (fun j => by fin_cases j <;> rfl) rfl rfl
  · exact hsum_eq rfl

private theorem g8RowEvalReal_g8RowOfTriple (s0 s1 s2 : Fin 6) (t u : ℝ) (nu : Fin 15 → ℝ) :
    g8RowEvalReal (g8RowOfTriple s0 s1 s2) t u nu =
      ∑ m : Fin 3 → Fin 3, g8TermEval s0 s1 s2 t u nu m := by
  let mk3 (m0 m1 m2 : Fin 3) : Fin 3 → Fin 3 :=
    fun i => match i.val with | 0 => m0 | 1 => m1 | _ => m2
  have hsum27 : ∀ f : (Fin 3 → Fin 3) → ℝ,
      ∑ m : Fin 3 → Fin 3, f m =
        ∑ m0 : Fin 3, ∑ m1 : Fin 3, ∑ m2 : Fin 3, f (mk3 m0 m1 m2) := by
    intro f
    let e : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) :=
      { toFun := fun ⟨m0, m1, m2⟩ => mk3 m0 m1 m2
        invFun := fun m => (m 0, m 1, m 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun m => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e]
    simp [Fintype.sum_prod_type, e]
  let step2 (m0 m1 m2 : ℕ) (acc : G8Row) : G8Row :=
    let w0 := g8BWFast s0 m0
    let w01 := polyMul w0 (g8BWFast s1 m1)
    let w := polyMul w01 (g8BWFast s2 m2)
    if w.isEmpty then acc else
    let termZ  := polyMul w (d3IntIFast8 m0 m1 m2)
    let termZv := polyMul w (d3IntIvFast8 m0 m1 m2)
    let r1 := { acc with pZ := polyAdd acc.pZ termZ, pZv := polyAdd acc.pZv termZv }
    let r2 := r1.addSideDiff (pairCode m1 m2) s0 termZ
    let r3 := r2.addSideDiff (pairCode m0 m2) s1 termZ
    r3.addSideDiff (pairCode m0 m1) s2 termZ
  let step1 (m0 m1 : ℕ) (acc : G8Row) : G8Row :=
    let w0 := g8BWFast s0 m0
    let w01 := polyMul w0 (g8BWFast s1 m1)
    if w01.isEmpty then acc else ([0, 1, 2]).foldl (fun a m2 => step2 m0 m1 m2 a) acc
  let step0 (m0 : ℕ) (acc : G8Row) : G8Row :=
    let w0 := g8BWFast s0 m0
    if w0.isEmpty then acc else ([0, 1, 2]).foldl (fun a m1 => step1 m0 m1 a) acc
  have hstep2 : ∀ (acc : G8Row) (m0 m1 m2 : Fin 3),
      g8RowEvalReal (step2 m0.val m1.val m2.val acc) t u nu =
      g8RowEvalReal acc t u nu + g8TermEval s0 s1 s2 t u nu (mk3 m0 m1 m2) := by
    intro acc m0 m1 m2
    dsimp only [step2]
    by_cases hw : (polyMul (polyMul (g8BWFast s0 m0.val) (g8BWFast s1 m1.val)) (g8BWFast s2 m2.val)).isEmpty = true
    · simp only [hw, ↓reduceIte]
      have hw0 : polyEvalInt (polyMul (polyMul (g8BWFast s0 m0.val) (g8BWFast s1 m1.val)) (g8BWFast s2 m2.val)) t = 0 := by
        rw [List.isEmpty_iff.mp hw, polyEvalInt_nil]
      rw [polyEvalInt_mul, polyEvalInt_mul,
          polyEvalInt_g8BWFast, polyEvalInt_g8BWFast, polyEvalInt_g8BWFast] at hw0
      unfold g8TermEval
      simp only [mk3, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hw0, zero_mul, add_zero]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      rw [g8RowEvalReal_addSideDiff, g8RowEvalReal_addSideDiff, g8RowEvalReal_addSideDiff]
      have hr1 :
          g8RowEvalReal
            { acc with
              pZ := polyAdd acc.pZ (polyMul (polyMul (polyMul (g8BWFast s0 m0.val) (g8BWFast s1 m1.val)) (g8BWFast s2 m2.val)) (d3IntIFast8 m0.val m1.val m2.val)),
              pZv := polyAdd acc.pZv (polyMul (polyMul (polyMul (g8BWFast s0 m0.val) (g8BWFast s1 m1.val)) (g8BWFast s2 m2.val)) (d3IntIvFast8 m0.val m1.val m2.val)) }
            t u nu =
          g8RowEvalReal acc t u nu +
            u * polyEvalInt (polyMul (polyMul (polyMul (g8BWFast s0 m0.val) (g8BWFast s1 m1.val)) (g8BWFast s2 m2.val)) (d3IntIFast8 m0.val m1.val m2.val)) t -
            polyEvalInt (polyMul (polyMul (polyMul (g8BWFast s0 m0.val) (g8BWFast s1 m1.val)) (g8BWFast s2 m2.val)) (d3IntIvFast8 m0.val m1.val m2.val)) t := by
        unfold g8RowEvalReal
        have hD : ∀ j : Fin 15,
            ({ acc with
               pZ := polyAdd acc.pZ (polyMul (polyMul (polyMul (g8BWFast s0 m0.val) (g8BWFast s1 m1.val)) (g8BWFast s2 m2.val)) (d3IntIFast8 m0.val m1.val m2.val)),
               pZv := polyAdd acc.pZv (polyMul (polyMul (polyMul (g8BWFast s0 m0.val) (g8BWFast s1 m1.val)) (g8BWFast s2 m2.val)) (d3IntIvFast8 m0.val m1.val m2.val)) } : G8Row).getD j =
            acc.getD j := by
          intro j; fin_cases j <;> rfl
        simp only [hD, polyEvalInt_add]
        ring
      rw [hr1]
      simp only [polyEvalInt_mul, polyEvalInt_g8BWFast, polyEvalInt_d3IntIFast8, polyEvalInt_d3IntIvFast8]
      unfold g8TermEval
      simp only [mk3, Fin.val_zero, Fin.val_one, Fin.val_two]
      have hsum :
          (∑ j : Fin 15, nu j *
            (((if pairCode m1.val m2.val = d3PairA j ∧ s0 = d3PairB j then (1 : ℝ) else 0) -
              (if pairCode m1.val m2.val = d3PairB j ∧ s0 = d3PairA j then (1 : ℝ) else 0)) +
             ((if pairCode m0.val m2.val = d3PairA j ∧ s1 = d3PairB j then (1 : ℝ) else 0) -
              (if pairCode m0.val m2.val = d3PairB j ∧ s1 = d3PairA j then (1 : ℝ) else 0)) +
             ((if pairCode m0.val m1.val = d3PairA j ∧ s2 = d3PairB j then (1 : ℝ) else 0) -
              (if pairCode m0.val m1.val = d3PairB j ∧ s2 = d3PairA j then (1 : ℝ) else 0)))) =
          (∑ j : Fin 15, nu j *
            ((if pairCode m1.val m2.val = d3PairA j ∧ s0 = d3PairB j then (1 : ℝ) else 0) -
             (if pairCode m1.val m2.val = d3PairB j ∧ s0 = d3PairA j then (1 : ℝ) else 0))) +
          (∑ j : Fin 15, nu j *
            ((if pairCode m0.val m2.val = d3PairA j ∧ s1 = d3PairB j then (1 : ℝ) else 0) -
             (if pairCode m0.val m2.val = d3PairB j ∧ s1 = d3PairA j then (1 : ℝ) else 0))) +
          (∑ j : Fin 15, nu j *
            ((if pairCode m0.val m1.val = d3PairA j ∧ s2 = d3PairB j then (1 : ℝ) else 0) -
             (if pairCode m0.val m1.val = d3PairB j ∧ s2 = d3PairA j then (1 : ℝ) else 0))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      ring
  have hstep1 : ∀ (acc : G8Row) (m0 m1 : Fin 3),
      g8RowEvalReal (step1 m0.val m1.val acc) t u nu =
      g8RowEvalReal acc t u nu + ∑ m2 : Fin 3, g8TermEval s0 s1 s2 t u nu (mk3 m0 m1 m2) := by
    intro acc m0 m1
    dsimp only [step1]
    by_cases hw01 : (polyMul (g8BWFast s0 m0.val) (g8BWFast s1 m1.val)).isEmpty = true
    · simp only [hw01, ↓reduceIte]
      have h0 : polyEvalInt (polyMul (g8BWFast s0 m0.val) (g8BWFast s1 m1.val)) t = 0 := by
        rw [List.isEmpty_iff.mp hw01, polyEvalInt_nil]
      rw [polyEvalInt_mul, polyEvalInt_g8BWFast, polyEvalInt_g8BWFast] at h0
      have hsum0 : ∑ m2 : Fin 3, g8TermEval s0 s1 s2 t u nu (mk3 m0 m1 m2) = 0 := by
        refine Finset.sum_eq_zero fun m2 _ => ?_
        unfold g8TermEval
        simp only [mk3, Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [h0, zero_mul, zero_mul]
      rw [hsum0, add_zero]
    · simp only [hw01, Bool.false_eq_true, ↓reduceIte]
      have hfold1 : ([0, 1, 2]).foldl (fun a m2 => step2 m0.val m1.val m2 a) acc =
          step2 m0.val m1.val (2 : Fin 3).val
            (step2 m0.val m1.val (1 : Fin 3).val
              (step2 m0.val m1.val (0 : Fin 3).val acc)) := rfl
      rw [hfold1, hstep2 _ m0 m1 2, hstep2 _ m0 m1 1, hstep2 _ m0 m1 0]
      simp only [Fin.sum_univ_three]
      ring
  have hstep0 : ∀ (acc : G8Row) (m0 : Fin 3),
      g8RowEvalReal (step0 m0.val acc) t u nu =
      g8RowEvalReal acc t u nu + ∑ m1 : Fin 3, ∑ m2 : Fin 3, g8TermEval s0 s1 s2 t u nu (mk3 m0 m1 m2) := by
    intro acc m0
    dsimp only [step0]
    by_cases hw0 : (g8BWFast s0 m0.val).isEmpty = true
    · simp only [hw0, ↓reduceIte]
      have h0 : polyEvalInt (g8BWFast s0 m0.val) t = 0 := by
        rw [List.isEmpty_iff.mp hw0, polyEvalInt_nil]
      rw [polyEvalInt_g8BWFast] at h0
      have hsum0 : ∑ m1 : Fin 3, ∑ m2 : Fin 3, g8TermEval s0 s1 s2 t u nu (mk3 m0 m1 m2) = 0 := by
        refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun m2 _ => ?_
        unfold g8TermEval
        simp only [mk3, Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [h0, zero_mul, zero_mul, zero_mul]
      rw [hsum0, add_zero]
    · simp only [hw0, Bool.false_eq_true, ↓reduceIte]
      have hfold0 : ([0, 1, 2]).foldl (fun a m1 => step1 m0.val m1 a) acc =
          step1 m0.val (2 : Fin 3).val
            (step1 m0.val (1 : Fin 3).val
              (step1 m0.val (0 : Fin 3).val acc)) := rfl
      rw [hfold0, hstep1 _ m0 2, hstep1 _ m0 1, hstep1 _ m0 0]
      simp only [Fin.sum_univ_three]
      ring
  have hrow_eq : g8RowOfTriple s0 s1 s2 =
      step0 (2 : Fin 3).val (step0 (1 : Fin 3).val (step0 (0 : Fin 3).val {})) := rfl
  rw [hsum27, hrow_eq, hstep0 _ 2, hstep0 _ 1, hstep0 _ 0, g8RowEvalReal_default, zero_add]
  simp only [Fin.sum_univ_three]

/-- Symmetry of the sum of `g8TermEval` over `m` under swapping `(s0, s1)`. -/
private theorem g8TriplePolys_eval_swap01 (s0 s1 s2 : Fin 6) (t u : ℝ) (nu : Fin 15 → ℝ) :
    ∑ m : Fin 3 → Fin 3, g8TermEval s0 s1 s2 t u nu m =
    ∑ m : Fin 3 → Fin 3, g8TermEval s1 s0 s2 t u nu m := by
  let sw : (Fin 3 → Fin 3) ≃ (Fin 3 → Fin 3) :=
    { toFun := fun m i => match i.val with | 0 => m 1 | 1 => m 0 | _ => m 2
      invFun := fun m i => match i.val with | 0 => m 1 | 1 => m 0 | _ => m 2
      left_inv := fun m => by ext i; fin_cases i <;> rfl
      right_inv := fun m => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp sw]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [g8TermEval, sw, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [polyEvalInt_d3InteriorI, polyEvalInt_d3InteriorI,
      polyEvalInt_d3InteriorIv, polyEvalInt_d3InteriorIv, pairCode_comm (m 1).val (m 0).val]
  have hadd : (m 1).val + (m 0).val + (m 2).val = (m 0).val + (m 1).val + (m 2).val := by omega
  rw [hadd]
  have hsum :
      ∑ j : Fin 15, nu j *
        (((if pairCode (m 0).val (m 2).val = d3PairA j ∧ s0 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 0).val (m 2).val = d3PairB j ∧ s0 = d3PairA j then (1 : ℝ) else 0)) +
         ((if pairCode (m 1).val (m 2).val = d3PairA j ∧ s1 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 1).val (m 2).val = d3PairB j ∧ s1 = d3PairA j then (1 : ℝ) else 0)) +
         ((if pairCode (m 0).val (m 1).val = d3PairA j ∧ s2 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 0).val (m 1).val = d3PairB j ∧ s2 = d3PairA j then (1 : ℝ) else 0))) =
      ∑ j : Fin 15, nu j *
        (((if pairCode (m 1).val (m 2).val = d3PairA j ∧ s1 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 1).val (m 2).val = d3PairB j ∧ s1 = d3PairA j then (1 : ℝ) else 0)) +
         ((if pairCode (m 0).val (m 2).val = d3PairA j ∧ s0 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 0).val (m 2).val = d3PairB j ∧ s0 = d3PairA j then (1 : ℝ) else 0)) +
         ((if pairCode (m 0).val (m 1).val = d3PairA j ∧ s2 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 0).val (m 1).val = d3PairB j ∧ s2 = d3PairA j then (1 : ℝ) else 0))) := by
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

/-- Symmetry of the sum of `g8TermEval` over `m` under swapping `(s1, s2)`. -/
private theorem g8TriplePolys_eval_swap12 (s0 s1 s2 : Fin 6) (t u : ℝ) (nu : Fin 15 → ℝ) :
    ∑ m : Fin 3 → Fin 3, g8TermEval s0 s1 s2 t u nu m =
    ∑ m : Fin 3 → Fin 3, g8TermEval s0 s2 s1 t u nu m := by
  let sw : (Fin 3 → Fin 3) ≃ (Fin 3 → Fin 3) :=
    { toFun := fun m i => match i.val with | 0 => m 0 | 1 => m 2 | _ => m 1
      invFun := fun m i => match i.val with | 0 => m 0 | 1 => m 2 | _ => m 1
      left_inv := fun m => by ext i; fin_cases i <;> rfl
      right_inv := fun m => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp sw]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [g8TermEval, sw, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [polyEvalInt_d3InteriorI, polyEvalInt_d3InteriorI,
      polyEvalInt_d3InteriorIv, polyEvalInt_d3InteriorIv, pairCode_comm (m 2).val (m 1).val]
  have hadd : (m 0).val + (m 2).val + (m 1).val = (m 0).val + (m 1).val + (m 2).val := by omega
  rw [hadd]
  have hsum :
      ∑ j : Fin 15, nu j *
        (((if pairCode (m 1).val (m 2).val = d3PairA j ∧ s0 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 1).val (m 2).val = d3PairB j ∧ s0 = d3PairA j then (1 : ℝ) else 0)) +
         ((if pairCode (m 0).val (m 1).val = d3PairA j ∧ s1 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 0).val (m 1).val = d3PairB j ∧ s1 = d3PairA j then (1 : ℝ) else 0)) +
         ((if pairCode (m 0).val (m 2).val = d3PairA j ∧ s2 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 0).val (m 2).val = d3PairB j ∧ s2 = d3PairA j then (1 : ℝ) else 0))) =
      ∑ j : Fin 15, nu j *
        (((if pairCode (m 1).val (m 2).val = d3PairA j ∧ s0 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 1).val (m 2).val = d3PairB j ∧ s0 = d3PairA j then (1 : ℝ) else 0)) +
         ((if pairCode (m 0).val (m 2).val = d3PairA j ∧ s2 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 0).val (m 2).val = d3PairB j ∧ s2 = d3PairA j then (1 : ℝ) else 0)) +
         ((if pairCode (m 0).val (m 1).val = d3PairA j ∧ s1 = d3PairB j then (1 : ℝ) else 0) -
          (if pairCode (m 0).val (m 1).val = d3PairB j ∧ s1 = d3PairA j then (1 : ℝ) else 0))) := by
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

/-- Every `(s0, s1, s2)` has the same evaluation as some sorted triple in `g8SortedTriples`. -/
private theorem exists_sorted_g8Triple (s0 s1 s2 : Fin 6) (t u : ℝ) (nu : Fin 15 → ℝ) :
    ∃ a b c : Fin 6, (a, b, c) ∈ g8SortedTriples ∧
      ∑ m : Fin 3 → Fin 3, g8TermEval s0 s1 s2 t u nu m =
      ∑ m : Fin 3 → Fin 3, g8TermEval a b c t u nu m := by
  have hmem : ∀ a b c : Fin 6, a ≤ b → b ≤ c → (a, b, c) ∈ g8SortedTriples := by
    decide
  -- Sort via 3 bubble swaps
  let s0' := min s0 s1
  let s1' := max s0 s1
  have h1 : ∑ m : Fin 3 → Fin 3, g8TermEval s0 s1 s2 t u nu m =
            ∑ m : Fin 3 → Fin 3, g8TermEval s0' s1' s2 t u nu m := by
    dsimp [s0', s1']
    by_cases h : s0 ≤ s1
    · rw [min_eq_left h, max_eq_right h]
    · have h' : s1 ≤ s0 := le_of_not_ge h
      rw [min_eq_right h', max_eq_left h']
      exact g8TriplePolys_eval_swap01 s0 s1 s2 t u nu
  let s1'' := min s1' s2
  let s2'' := max s1' s2
  have h2 : ∑ m : Fin 3 → Fin 3, g8TermEval s0' s1' s2 t u nu m =
            ∑ m : Fin 3 → Fin 3, g8TermEval s0' s1'' s2'' t u nu m := by
    dsimp [s1'', s2'']
    by_cases h : s1' ≤ s2
    · rw [min_eq_left h, max_eq_right h]
    · have h' : s2 ≤ s1' := le_of_not_ge h
      rw [min_eq_right h', max_eq_left h']
      exact g8TriplePolys_eval_swap12 s0' s1' s2 t u nu
  let a := min s0' s1''
  let b := max s0' s1''
  have h3 : ∑ m : Fin 3 → Fin 3, g8TermEval s0' s1'' s2'' t u nu m =
            ∑ m : Fin 3 → Fin 3, g8TermEval a b s2'' t u nu m := by
    dsimp [a, b]
    by_cases h : s0' ≤ s1''
    · rw [min_eq_left h, max_eq_right h]
    · have h' : s1'' ≤ s0' := le_of_not_ge h
      rw [min_eq_right h', max_eq_left h']
      exact g8TriplePolys_eval_swap01 s0' s1'' s2'' t u nu
  have hab : a ≤ b := min_le_max
  have hbc : b ≤ s2'' := by
    dsimp [b, s0', s1', s1'', s2'']
    exact max_le (le_trans (min_le_max) (le_max_left _ _)) (le_trans (min_le_right _ _) (le_max_right _ _))
  exact ⟨a, b, s2'', hmem a b s2'' hab hbc, h1.trans (h2.trans h3)⟩

/-- When `E = ∅`, `configSlackReal F (fun _ _ => false)` equals the sum of `g8TermEval` over `m`. -/
theorem configSlackReal_emptyE_eq_g8 (F : Fin 12 → Bool) (t u : ℝ) (nu : Fin 15 → ℝ) :
    let side (i : Fin 3) : Fin 6 :=
      pairCode
        ((if F (leafIdx i 0 0) then 1 else 0) + (if F (leafIdx i 0 1) then 1 else 0))
        ((if F (leafIdx i 1 0) then 1 else 0) + (if F (leafIdx i 1 1) then 1 else 0))
    configSlackReal F (fun _ _ => false) t u nu =
      ∑ m : Fin 3 → Fin 3, g8TermEval (side 0) (side 1) (side 2) t u nu m := by
  intro side
  unfold configSlackReal
  dsimp only
  have hvalid : ∀ L : Fin 12 → Bool,
      isValidLeafSet F (fun _ _ => false) L ↔ ∀ l, L l = true → F l = true := by
    intro L; simp [isValidLeafSet]
  have huncov : ∀ L l, leafUncovered F (fun _ _ => false) L l = F l := by
    intro L l; simp [leafUncovered]
  have hsideB : ∀ L i, leafSideB F (fun _ _ => false) L i = side i := by
    intro L i; simp [leafSideB, leafUncovW, huncov, side]
  -- Group `L` by `m(L) : Fin 3 → Fin 3` where `(m L i).val = leafBranchM L i`
  let mFn (L : Fin 12 → Bool) : Fin 3 → Fin 3 :=
    fun i => ⟨leafBranchM L i, by
      unfold leafBranchM; split_ifs <;> omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := mFn) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  -- Inside fiber `mFn L = m`, the interior factor is independent of `L`!
  have hconst : ∀ L ∈ (Finset.univ.filter (isValidLeafSet F (fun _ _ => false))).filter
      (fun L => mFn L = m),
      t ^ leafCard L *
        (u * polyEvalInt (d3InteriorI (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t -
         polyEvalInt (d3InteriorIv (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t -
         (∑ j : Fin 15, nu j * leafEdgeDiff F (fun _ _ => false) L j) *
           polyEvalInt (d3InteriorI (leafBranchM L 0) (leafBranchM L 1) (leafBranchM L 2)) t) =
      t ^ leafCard L *
        (u * polyEvalInt (d3InteriorI (m 0).val (m 1).val (m 2).val) t -
         polyEvalInt (d3InteriorIv (m 0).val (m 1).val (m 2).val) t -
         (∑ j : Fin 15, nu j *
           (((if pairCode (m 1).val (m 2).val = d3PairA j ∧ side 0 = d3PairB j then (1 : ℝ) else 0) -
             (if pairCode (m 1).val (m 2).val = d3PairB j ∧ side 0 = d3PairA j then (1 : ℝ) else 0)) +
            ((if pairCode (m 0).val (m 2).val = d3PairA j ∧ side 1 = d3PairB j then (1 : ℝ) else 0) -
             (if pairCode (m 0).val (m 2).val = d3PairB j ∧ side 1 = d3PairA j then (1 : ℝ) else 0)) +
            ((if pairCode (m 0).val (m 1).val = d3PairA j ∧ side 2 = d3PairB j then (1 : ℝ) else 0) -
             (if pairCode (m 0).val (m 1).val = d3PairB j ∧ side 2 = d3PairA j then (1 : ℝ) else 0)))) *
           polyEvalInt (d3InteriorI (m 0).val (m 1).val (m 2).val) t) := by
    intro L hL
    have hm : mFn L = m := (Finset.mem_filter.mp hL).2
    have hm_i : ∀ i : Fin 3, leafBranchM L i = (m i).val := fun i => by
      have := congrArg (fun f => (f i).val) hm
      exact this
    have hsa0 : leafSideA L 0 = pairCode (m 1).val (m 2).val := by simp [leafSideA, hm_i]
    have hsa1 : leafSideA L 1 = pairCode (m 0).val (m 2).val := by simp [leafSideA, hm_i]
    have hsa2 : leafSideA L 2 = pairCode (m 0).val (m 1).val := by simp [leafSideA, hm_i]
    simp only [hm_i, leafEdgeDiff, hsideB, Fin.sum_univ_three, hsa0, hsa1, hsa2]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  unfold g8TermEval
  dsimp only
  congr 1
  -- Show the leaf-weight fiber sum factors across the 3 branches `Fin 3 → (Fin 4 → Bool)`!
  let e12 : (Fin 3 → (Fin 2 → Fin 2 → Bool)) ≃ (Fin 12 → Bool) :=
    { toFun := fun f l => f (leafBranch l) (leafSub l) (leafBit l)
      invFun := fun L i j k => L (leafIdx i j k)
      left_inv := fun f => by ext i j k; simp [leafBranch_idx, leafSub_idx, leafBit_idx]
      right_inv := fun L => by ext l; simp [leafIdx_inv] }
  let branchFinset (i : Fin 3) : Finset (Fin 2 → Fin 2 → Bool) :=
    Finset.univ.filter (fun b =>
      (∀ j k, b j k = true → F (leafIdx i j k) = true) ∧
      ((if !b 0 0 && !b 0 1 then 1 else 0) + (if !b 1 0 && !b 1 1 then 1 else 0)) = (m i).val)
  have hpi :
      ∑ L ∈ (Finset.univ.filter (isValidLeafSet F (fun _ _ => false))).filter (fun L => mFn L = m),
        t ^ leafCard L =
      ∑ f ∈ Fintype.piFinset branchFinset,
        ∏ i : Fin 3, t ^ ((if f i 0 0 then 1 else 0) + (if f i 0 1 then 1 else 0) +
                          (if f i 1 0 then 1 else 0) + (if f i 1 1 then 1 else 0)) := by
    symm
    refine Finset.sum_nbij' (fun f => e12 f) (fun L => e12.symm L) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(hvalid _).mpr ?_, ?_⟩
      · intro l hl
        have hfl := (Finset.mem_filter.mp (hf (leafBranch l))).2.1 (leafSub l) (leafBit l) hl
        rwa [leafIdx_inv] at hfl
      · ext i
        have hmi := (Finset.mem_filter.mp (hf i)).2.2
        simpa [mFn, leafBranchM, leafFreeW, e12, leafBranch_idx, leafSub_idx, leafBit_idx] using hmi
    · intro L hL
      rw [Finset.mem_filter, Finset.mem_filter] at hL
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j k h => (hvalid L).mp hL.1.2 (leafIdx i j k) h, ?_⟩
      have := congrArg (fun f => (f i).val) hL.2
      simpa [mFn, leafBranchM, leafFreeW, e12] using this
    · intro f _; exact e12.symm_apply_apply f
    · intro L _; exact e12.apply_symm_apply L
    · intro f _
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      unfold leafCard
      rw [Finset.card_filter]
      let eIdx : (Fin 3 × Fin 2 × Fin 2) ≃ Fin 12 :=
        { toFun := fun ⟨i, j, k⟩ => leafIdx i j k
          invFun := fun l => (leafBranch l, leafSub l, leafBit l)
          left_inv := fun ⟨i, j, k⟩ => by simp [leafBranch_idx, leafSub_idx, leafBit_idx]
          right_inv := fun l => leafIdx_inv l }
      rw [← Equiv.sum_comp eIdx]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e12, eIdx, Equiv.coe_fn_mk,
        leafBranch_idx, leafSub_idx, leafBit_idx]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  rw [hpi, sum_piFinset_prod (f := fun (_ : Fin 3) (b : Fin 2 → Fin 2 → Bool) =>
      t ^ ((if b 0 0 then 1 else 0) + (if b 0 1 then 1 else 0) +
           (if b 1 0 then 1 else 0) + (if b 1 1 then 1 else 0))), Fin.prod_univ_three]
  -- Evaluate each branch sum `∑ b ∈ branchFinset i` by factoring the two depth-2 sub-branches!
  have hsub0 : ∀ (x0 x1 : Bool),
      ∑ b0 : Bool, ∑ b1 : Bool,
        (if ((b0 = true → x0 = true) ∧ (b1 = true → x1 = true) ∧ (!b0 && !b1) = false)
         then t ^ ((if b0 then 1 else 0) + (if b1 then 1 else 0)) else (0 : ℝ)) =
      (1 + t) ^ ((if x0 then 1 else 0) + (if x1 then 1 else 0)) - 1 := by
    intro x0 x1; cases x0 <;> cases x1 <;> simp <;> ring
  have hsub1 : ∀ (x0 x1 : Bool),
      ∑ b0 : Bool, ∑ b1 : Bool,
        (if ((b0 = true → x0 = true) ∧ (b1 = true → x1 = true) ∧ (!b0 && !b1) = true)
         then t ^ ((if b0 then 1 else 0) + (if b1 then 1 else 0)) else (0 : ℝ)) = 1 := by
    intro x0 x1; cases x0 <;> cases x1 <;> simp
  have hsp_symm : ∀ a b : Fin 3,
      sidePair (pairCode a.val b.val) = (a.val, b.val) ∨
      sidePair (pairCode a.val b.val) = (b.val, a.val) := by decide
  have hbranch : ∀ i : Fin 3,
      ∑ b ∈ branchFinset i,
        t ^ ((if b 0 0 then 1 else 0) + (if b 0 1 then 1 else 0) +
             (if b 1 0 then 1 else 0) + (if b 1 1 then 1 else 0)) =
      polyEvalInt (g8BranchWeight (side i) (m i).val) t := by
    intro i
    rw [polyEvalInt_g8BranchWeight]
    let e4 : ((Bool × Bool) × (Bool × Bool)) ≃ (Fin 2 → Fin 2 → Bool) :=
      { toFun := fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ j k =>
          match j.val, k.val with
          | 0, 0 => a0 | 0, _ => a1
          | _, 0 => b0 | _, _ => b1
        invFun := fun b => ((b 0 0, b 0 1), (b 1 0, b 1 1))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun b => by ext j k; fin_cases j <;> fin_cases k <;> rfl }
    dsimp only [branchFinset]
    rw [Finset.sum_filter, ← Equiv.sum_comp e4]
    simp only [Fintype.sum_prod_type, e4, Equiv.coe_fn_mk, Fin.forall_fin_two,
      Fin.val_zero, Fin.val_one]
    set x00 := F (leafIdx i 0 0)
    set x01 := F (leafIdx i 0 1)
    set x10 := F (leafIdx i 1 0)
    set x11 := F (leafIdx i 1 1)
    set p0 := (if x00 then 1 else 0) + (if x01 then 1 else 0)
    set p1 := (if x10 then 1 else 0) + (if x11 then 1 else 0)
    have hp0 : p0 < 3 := by dsimp [p0]; split_ifs <;> omega
    have hp1 : p1 < 3 := by dsimp [p1]; split_ifs <;> omega
    have hside_i : side i = pairCode p0 p1 := rfl
    have hpow : ∀ (a0 a1 b0 b1 : Bool),
        t ^ ((if a0 then 1 else 0) + (if a1 then 1 else 0) +
             (if b0 then 1 else 0) + (if b1 then 1 else 0)) =
        t ^ ((if a0 then 1 else 0) + (if a1 then 1 else 0)) *
        t ^ ((if b0 then 1 else 0) + (if b1 then 1 else 0)) := by
      intro a0 a1 b0 b1; rw [← pow_add, add_assoc]
    have hfact : ∀ (c0 c1 : Bool),
        (∑ a0 : Bool, ∑ a1 : Bool, ∑ b0 : Bool, ∑ b1 : Bool,
          if (((a0 = true → x00 = true) ∧ (a1 = true → x01 = true)) ∧
              ((b0 = true → x10 = true) ∧ (b1 = true → x11 = true))) ∧
             ((!a0 && !a1) = c0 ∧ (!b0 && !b1) = c1)
          then t ^ ((if a0 then 1 else 0) + (if a1 then 1 else 0) +
                    (if b0 then 1 else 0) + (if b1 then 1 else 0))
          else (0 : ℝ)) =
        (∑ a0 : Bool, ∑ a1 : Bool,
          if ((a0 = true → x00 = true) ∧ (a1 = true → x01 = true) ∧ (!a0 && !a1) = c0)
          then t ^ ((if a0 then 1 else 0) + (if a1 then 1 else 0)) else (0 : ℝ)) *
        (∑ b0 : Bool, ∑ b1 : Bool,
          if ((b0 = true → x10 = true) ∧ (b1 = true → x11 = true) ∧ (!b0 && !b1) = c1)
          then t ^ ((if b0 then 1 else 0) + (if b1 then 1 else 0)) else (0 : ℝ)) := by
      intro c0 c1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
        Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
      rw [hpow]
      have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℝ),
          (if P ∧ Q then a * b else 0) = (if P then a else 0) * (if Q then b else 0) :=
        fun P Q _ _ a b => by by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      have hiff : ((((a0 = true → x00 = true) ∧ (a1 = true → x01 = true)) ∧
          ((b0 = true → x10 = true) ∧ (b1 = true → x11 = true))) ∧
          ((!a0 && !a1) = c0 ∧ (!b0 && !b1) = c1)) ↔
          (((a0 = true → x00 = true) ∧ (a1 = true → x01 = true) ∧ (!a0 && !a1) = c0) ∧
           ((b0 = true → x10 = true) ∧ (b1 = true → x11 = true) ∧ (!b0 && !b1) = c1)) :=
        ⟨fun h => ⟨⟨h.1.1.1, h.1.1.2, h.2.1⟩, ⟨h.1.2.1, h.1.2.2, h.2.2⟩⟩,
         fun h => ⟨⟨⟨h.1.1, h.1.2.1⟩, ⟨h.2.1, h.2.2.1⟩⟩, ⟨h.1.2.2, h.2.2.2⟩⟩⟩
      simp_rw [hiff]
      exact hite _ _ _ _
    generalize hmi : (m i) = mi
    fin_cases mi
    · have heq0 : ∀ (a0 a1 b0 b1 : Bool),
          ((if (!a0 && !a1) = true then 1 else 0) + (if (!b0 && !b1) = true then 1 else 0) = 0) ↔
          ((!a0 && !a1) = false ∧ (!b0 && !b1) = false) := by decide
      simp_rw [heq0]
      rw [hfact false false, hsub0, hsub0, hside_i]
      rcases hsp_symm ⟨p0, hp0⟩ ⟨p1, hp1⟩ with h | h <;> rw [h] <;> dsimp only [p0, p1] <;> ring
    · have hsplit1 : ∀ (a0 a1 b0 b1 : Bool),
          (if (((a0 = true → x00 = true) ∧ (a1 = true → x01 = true)) ∧
               ((b0 = true → x10 = true) ∧ (b1 = true → x11 = true))) ∧
              ((if (!a0 && !a1) = true then 1 else 0) + (if (!b0 && !b1) = true then 1 else 0) = 1)
           then t ^ ((if a0 then 1 else 0) + (if a1 then 1 else 0) +
                     (if b0 then 1 else 0) + (if b1 then 1 else 0))
           else (0 : ℝ)) =
          (if (((a0 = true → x00 = true) ∧ (a1 = true → x01 = true)) ∧
               ((b0 = true → x10 = true) ∧ (b1 = true → x11 = true))) ∧
              ((!a0 && !a1) = true ∧ (!b0 && !b1) = false)
           then t ^ ((if a0 then 1 else 0) + (if a1 then 1 else 0) +
                     (if b0 then 1 else 0) + (if b1 then 1 else 0))
           else (0 : ℝ)) +
          (if (((a0 = true → x00 = true) ∧ (a1 = true → x01 = true)) ∧
               ((b0 = true → x10 = true) ∧ (b1 = true → x11 = true))) ∧
              ((!a0 && !a1) = false ∧ (!b0 && !b1) = true)
           then t ^ ((if a0 then 1 else 0) + (if a1 then 1 else 0) +
                     (if b0 then 1 else 0) + (if b1 then 1 else 0))
           else (0 : ℝ)) := by
        intro a0 a1 b0 b1
        cases (!a0 && !a1) <;> cases (!b0 && !b1) <;> simp
      simp_rw [hsplit1, Finset.sum_add_distrib]
      rw [hfact true false, hfact false true, hsub1, hsub0, hsub0, hsub1, hside_i]
      rcases hsp_symm ⟨p0, hp0⟩ ⟨p1, hp1⟩ with h | h <;> rw [h] <;> dsimp only [p0, p1] <;> ring
    · have heq2 : ∀ (a0 a1 b0 b1 : Bool),
          ((if (!a0 && !a1) = true then 1 else 0) + (if (!b0 && !b1) = true then 1 else 0) = 2) ↔
          ((!a0 && !a1) = true ∧ (!b0 && !b1) = true) := by decide
      simp_rw [heq2]
      rw [hfact true true, hsub1, hsub1]
      ring
  rw [hbranch 0, hbranch 1, hbranch 2]

/-! ### Linking `checkG8TripleAll13` certificates to interval bounds -/

/-- Soundness of `g8All56_ok`: uses the occupancy inequality to bound the normalized log-partition increment
on `[cert.A / cert.Q, cert.B / cert.Q]` for every nonempty finite cubic graph of girth `≥ 8`. -/
theorem girthEight_interval_bound {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.IsRegularOfDegree 3) (hg8 : (8 : ℕ∞) ≤ G.egirth)
    (iv : Fin 13) :
    (Real.log (indepPoly G (((g8Certs[iv.val]!).B : ℝ) / ((g8Certs[iv.val]!).Q : ℝ))) -
     Real.log (indepPoly G (((g8Certs[iv.val]!).A : ℝ) / ((g8Certs[iv.val]!).Q : ℝ)))) / (n : ℝ) ≤
    ((g8IntervalUpperRat g8Certs[iv.val]! : ℚ) : ℝ) := by
  let cert := g8Certs[iv.val]!
  have hA : 0 < cert.A := (show ∀ k : Fin 13, 0 < (g8Certs[k.val]!).A by decide) iv
  have hAB : cert.A ≤ cert.B := (show ∀ k : Fin 13, (g8Certs[k.val]!).A ≤ (g8Certs[k.val]!).B by decide) iv
  have hQ : 0 < cert.Q := (show ∀ k : Fin 13, 0 < (g8Certs[k.val]!).Q by decide) iv
  have hD : 0 < cert.D := (show ∀ k : Fin 13, (0 : ℤ) < (g8Certs[k.val]!).D by decide) iv
  have hu_len : cert.u.length ≤ 5 := (show ∀ k : Fin 13, (g8Certs[k.val]!).u.length ≤ 5 by decide) iv
  have hg7 : (7 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg8
  have ha_pos : (0 : ℝ) < (cert.A : ℝ) / (cert.Q : ℝ) :=
    div_pos (Nat.cast_pos.mpr hA) (Nat.cast_pos.mpr hQ)
  have hab : (cert.A : ℝ) / (cert.Q : ℝ) ≤ (cert.B : ℝ) / (cert.Q : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hAB) (Nat.cast_nonneg _)
  have hDpos : (0 : ℝ) < (cert.D : ℝ) := Int.cast_pos.mpr hD
  let u0 : ℝ := (polyAt cert.u 0 : ℝ) / (cert.D : ℝ)
  let u1 : ℝ := (polyAt cert.u 1 : ℝ) / (cert.D : ℝ)
  let u2 : ℝ := (polyAt cert.u 2 : ℝ) / (cert.D : ℝ)
  let u3 : ℝ := (polyAt cert.u 3 : ℝ) / (cert.D : ℝ)
  let u4 : ℝ := (polyAt cert.u 4 : ℝ) / (cert.D : ℝ)
  have hstep :
      (Real.log (indepPoly G ((cert.B : ℝ) / (cert.Q : ℝ))) -
       Real.log (indepPoly G ((cert.A : ℝ) / (cert.Q : ℝ)))) / (n : ℝ) ≤
      u0 * Real.log (((cert.B : ℝ) / (cert.Q : ℝ)) / ((cert.A : ℝ) / (cert.Q : ℝ))) +
        u1 * ((cert.B : ℝ) / (cert.Q : ℝ) - (cert.A : ℝ) / (cert.Q : ℝ)) +
        u2 * (((cert.B : ℝ) / (cert.Q : ℝ)) ^ 2 - ((cert.A : ℝ) / (cert.Q : ℝ)) ^ 2) / 2 +
        u3 * (((cert.B : ℝ) / (cert.Q : ℝ)) ^ 3 - ((cert.A : ℝ) / (cert.Q : ℝ)) ^ 3) / 3 +
        u4 * (((cert.B : ℝ) / (cert.Q : ℝ)) ^ 4 - ((cert.A : ℝ) / (cert.Q : ℝ)) ^ 4) / 4 := by
    refine log_indepPoly_interval_deg4_le hn G ha_pos hab u0 u1 u2 u3 u4 ?_
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (lt_trans ha_pos ht.1)
    have hta : (cert.A : ℝ) / (cert.Q : ℝ) ≤ t := le_of_lt ht.1
    have htb : t ≤ (cert.B : ℝ) / (cert.Q : ℝ) := le_of_lt ht.2
    have hu_eq : u0 + u1 * t + u2 * t ^ 2 + u3 * t ^ 3 + u4 * t ^ 4 =
        polyEvalInt cert.u t / (cert.D : ℝ) := by
      rw [polyEvalInt_eq_sum cert.u 4 hu_len]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one, u0, u1, u2, u3, u4]
      ring
    rw [hu_eq]
    let B (v : Fin n) : Depth3Ball G v := buildDepth3Ball G hc hg7 v
    let nuVal : Fin 15 → ℝ := fun j => polyEvalInt (cert.nu.getD j.val []) t / (cert.D : ℝ)
    refine weak_duality_from_local_ball G (sideOf3 G) d3PairA d3PairB
      (fun v => ball3Finset (B v)) ht0 (polyEvalInt cert.u t / (cert.D : ℝ)) nuVal ?_
    intro v J hJ
    rw [depth3_local_sum_eq G hc v (B v) J hJ]
    -- Show `ballLeafE G (B v) J = fun _ _ => false` since `8 ≤ G.egirth`!
    have hEempty : ballLeafE G (B v) J = fun _ _ => false := by
      ext l1 l2
      simp only [ballLeafE, Depth3Ball.leaf,
        (B v).not_adj_xx_of_girth8 hg8, decide_false, Bool.and_false]
    rw [hEempty, configSlackReal_emptyE_eq_g8]
    rcases exists_sorted_g8Triple _ _ _ t (polyEvalInt cert.u t / (cert.D : ℝ)) nuVal with
      ⟨a, b, c, hmem, heq⟩
    rw [heq]
    -- Use `g8All56_ok` on `(a, b, c) ∈ g8SortedTriples`
    let row := g8RowOfTriple a b c
    let sp := g8RowSlack cert row
    have hsp_nn : 0 ≤ polyEvalInt sp t := by
      have hall := g8All56_ok
      rw [List.all_eq_true] at hall
      have htri := hall (a, b, c) hmem
      have hrow := checkG8TripleAll13_get a b c htri iv
      unfold checkG8RowInterval at hrow
      simp only [forceIntList_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow
      rcases hrow with ⟨hlen, hdots⟩
      have hbm := bernMats13_ok
      unfold checkBernMats13 at hbm
      rw [List.all_eq_true] at hbm
      have hbm_iv := hbm iv.val (List.mem_range.mpr iv.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hbm_iv
      rcases hbm_iv with ⟨hMlen, hMrows⟩
      rw [polyEvalInt_eq_sum sp 19 hlen]
      refine poly_nonneg_of_bernstein_nonneg cert.A cert.B cert.Q 19 hQ hAB
        (polyAt sp) ?_ hta htb
      intro i hi
      have hi_lt : i < 20 := Finset.mem_range.mp hi
      have hrow_i := hMrows i (List.mem_range.mpr hi_lt)
      rcases hrow_i with ⟨hMilen, hMentries⟩
      have hmem_Mi : (bernMats13.getD iv.val []).getD i [] ∈ bernMats13.getD iv.val [] :=
        list_getD_mem_of_lt _ i [] (by omega)
      have hdot_nn := dotIntNatNonneg_spec sp _ hlen hMilen (hdots _ hmem_Mi)
      refine le_trans hdot_nn (le_of_eq ?_)
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < 20 := Finset.mem_range.mp hm
      rw [hMentries m (List.mem_range.mpr hm_lt), bernsteinEntryFast_eq]
    -- Divide `hsp_nn` by `cert.D > 0`
    rw [← g8RowEvalReal_g8RowOfTriple a b c t (polyEvalInt cert.u t / (cert.D : ℝ)) nuVal]
    have hmul : polyEvalInt sp t =
        (cert.D : ℝ) * g8RowEvalReal row t (polyEvalInt cert.u t / (cert.D : ℝ)) nuVal :=
      polyEvalInt_g8RowSlack cert row t hDpos
    exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hsp_nn) hDpos
  -- Bound the log ratio `(B/Q) / (A/Q) = B / A` via `logDivLoRat` / `logDivHiRat`!
  refine le_trans hstep ?_
  have hQne : (cert.Q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hQ)
  have hdiv_eq : ((cert.B : ℝ) / (cert.Q : ℝ)) / ((cert.A : ℝ) / (cert.Q : ℝ)) =
      (cert.B : ℝ) / (cert.A : ℝ) := div_div_div_cancel_right₀ hQne _ _
  rw [hdiv_eq]
  unfold g8IntervalUpperRat
  dsimp only
  push_cast
  have hlog_part :
      u0 * Real.log ((cert.B : ℝ) / (cert.A : ℝ)) ≤
        ((polyAt cert.u 0 : ℝ) / (cert.D : ℝ)) *
          ((if (0 : ℚ) ≤ (polyAt cert.u 0 : ℚ) / (cert.D : ℚ)
            then logDivHiRat 8 cert.B cert.A else logDivLoRat 8 cert.B cert.A : ℚ) : ℝ) := by
    dsimp [u0]
    split_ifs with hsign
    · have hu0_nn : (0 : ℝ) ≤ (polyAt cert.u 0 : ℝ) / (cert.D : ℝ) := by
        exact_mod_cast hsign
      exact mul_le_mul_of_nonneg_left (log_le_logDivHiRat 8 cert.B cert.A hA hAB) hu0_nn
    · have hu0_le : (polyAt cert.u 0 : ℝ) / (cert.D : ℝ) ≤ 0 := by
        have hlt : (polyAt cert.u 0 : ℚ) / (cert.D : ℚ) ≤ 0 := le_of_not_ge hsign
        exact_mod_cast hlt
      exact mul_le_mul_of_nonpos_left (logDivLoRat_le_log 8 cert.B cert.A hA hAB) hu0_le
  dsimp [u1, u2, u3, u4] at *
  linarith

/-- Theorem 3 (canonical `Challenge.lean` signature): every nonempty finite cubic graph of girth `≥ 8` satisfies
`Real.log (independentSetCount G) / n ≤ Real.log 476187 / 30 + 0.000008404413609419833539`. -/
theorem girthEightBound (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.IsRegularOfDegree 3) (hg : 8 ≤ G.egirth) :
    Real.log (independentSetCount G) / n ≤
      Real.log 476187 / 30 + 0.000008404413609419833539 := by
  have hg6 : (6 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hhead : Real.log (indepPoly G ((1 : ℝ) / 32)) / (n : ℝ) ≤ ((headUpperRat : ℚ) : ℝ) := by
    have h := girthSix_head_bound hn G hc hg6
    convert h using 1
    unfold headUpperRat
    rw [foldl_range_add_eq_sum, zero_add]
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun p =>
      ((polyAt d2HeadU (p + 1) : ℝ) / (d2Scale : ℝ)) * ((1 : ℝ) / 32) ^ (p + 1) / (p + 1 : ℝ))]
  -- Apply `girthEight_interval_bound` on all 13 intervals `0..12`
  have hstep_ep : ∀ (a b : ℝ) (iv : Fin 13) (an bn qn : ℕ),
      (g8Certs[iv.val]!).A = an → (g8Certs[iv.val]!).B = bn → (g8Certs[iv.val]!).Q = qn →
      (an : ℝ) / (qn : ℝ) = a → (bn : ℝ) / (qn : ℝ) = b →
      (Real.log (indepPoly G b) - Real.log (indepPoly G a)) / (n : ℝ) ≤
        ((g8IntervalUpperRat g8Certs[iv.val]! : ℚ) : ℝ) := by
    intro a b iv an bn qn hA hB hQ ha hb
    have h := girthEight_interval_bound hn G hc hg iv
    rw [hA, hB, hQ, ha, hb] at h
    exact h
  have s0  := hstep_ep (1/32) (1/16) ⟨0,  by decide⟩ 1 2 32 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s1  := hstep_ep (1/16) (3/32) ⟨1,  by decide⟩ 2 3 32 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s2  := hstep_ep (3/32) (1/8)  ⟨2,  by decide⟩ 3 4 32 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s3  := hstep_ep (1/8)  (3/16) ⟨3,  by decide⟩ 2 3 16 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s4  := hstep_ep (3/16) (1/4)  ⟨4,  by decide⟩ 3 4 16 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s5  := hstep_ep (1/4)  (5/16) ⟨5,  by decide⟩ 4 5 16 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s6  := hstep_ep (5/16) (3/8)  ⟨6,  by decide⟩ 5 6 16 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s7  := hstep_ep (3/8)  (7/16) ⟨7,  by decide⟩ 6 7 16 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s8  := hstep_ep (7/16) (1/2)  ⟨8,  by decide⟩ 7 8 16 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s9  := hstep_ep (1/2)  (5/8)  ⟨9,  by decide⟩ 4 5 8  (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s10 := hstep_ep (5/8)  (3/4)  ⟨10, by decide⟩ 5 6 8  (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s11 := hstep_ep (3/4)  (7/8)  ⟨11, by decide⟩ 6 7 8  (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have s12 := hstep_ep (7/8)  1      ⟨12, by decide⟩ 7 8 8  (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have htot_rat :
      ((headUpperRat : ℚ) : ℝ) +
        (((g8IntervalUpperRat g8Certs[0]! : ℚ) : ℝ) + ((g8IntervalUpperRat g8Certs[1]! : ℚ) : ℝ) +
         ((g8IntervalUpperRat g8Certs[2]! : ℚ) : ℝ) + ((g8IntervalUpperRat g8Certs[3]! : ℚ) : ℝ) +
         ((g8IntervalUpperRat g8Certs[4]! : ℚ) : ℝ) + ((g8IntervalUpperRat g8Certs[5]! : ℚ) : ℝ) +
         ((g8IntervalUpperRat g8Certs[6]! : ℚ) : ℝ) + ((g8IntervalUpperRat g8Certs[7]! : ℚ) : ℝ) +
         ((g8IntervalUpperRat g8Certs[8]! : ℚ) : ℝ) + ((g8IntervalUpperRat g8Certs[9]! : ℚ) : ℝ) +
         ((g8IntervalUpperRat g8Certs[10]! : ℚ) : ℝ) + ((g8IntervalUpperRat g8Certs[11]! : ℚ) : ℝ) +
         ((g8IntervalUpperRat g8Certs[12]! : ℚ) : ℝ)) ≤
      ((fhLowerRat : ℚ) : ℝ) + (8404413609419833539 : ℝ) / (10 ^ 24 : ℝ) := by
    have hr :
        ((headUpperRat +
          (g8IntervalUpperRat g8Certs[0]! + g8IntervalUpperRat g8Certs[1]! +
           g8IntervalUpperRat g8Certs[2]! + g8IntervalUpperRat g8Certs[3]! +
           g8IntervalUpperRat g8Certs[4]! + g8IntervalUpperRat g8Certs[5]! +
           g8IntervalUpperRat g8Certs[6]! + g8IntervalUpperRat g8Certs[7]! +
           g8IntervalUpperRat g8Certs[8]! + g8IntervalUpperRat g8Certs[9]! +
           g8IntervalUpperRat g8Certs[10]! + g8IntervalUpperRat g8Certs[11]! +
           g8IntervalUpperRat g8Certs[12]!) : ℚ) : ℝ) ≤
        ((fhLowerRat + (8404413609419833539 : ℚ) / (10 ^ 24 : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast g8TotalUpper_le_target
    simpa [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hr
  have hfh := fhLowerRat_le_log_tutteCoxeter
  have hdec : (0.000008404413609419833539 : ℝ) = (8404413609419833539 : ℝ) / (10 ^ 24 : ℝ) := by
    norm_num
  rw [← indepPoly_one G, hdec]
  simp only [sub_div] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  linarith

end CubicGirth
