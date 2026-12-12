module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Exact integer polynomial arithmetic on `List ℤ` and finite product helper -/

def polyEvalInt (p : List ℤ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range p.length, ((p.getD k 0 : ℤ) : ℝ) * t ^ k

def polyAt (p : List ℤ) (k : ℕ) : ℤ := p.getD k 0

theorem polyAt_eq_zero_of_ge (p : List ℤ) {k : ℕ} (hk : p.length ≤ k) : polyAt p k = 0 := by
  unfold polyAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
  rfl

theorem polyEvalInt_eq_sum_of_le (p : List ℤ) (m : ℕ) (hm : p.length ≤ m) (t : ℝ) :
    polyEvalInt p t = ∑ k ∈ Finset.range m, (polyAt p k : ℝ) * t ^ k := by
  unfold polyEvalInt polyAt
  refine Finset.sum_subset (Finset.range_mono hm) ?_
  intro k _ hnot
  rw [Finset.mem_range] at hnot
  have h0 : p.getD k 0 = 0 := polyAt_eq_zero_of_ge p (Nat.le_of_not_lt hnot)
  rw [h0]
  simp

theorem polyEvalInt_eq_sum (p : List ℤ) (d : ℕ) (hd : p.length ≤ d + 1) (t : ℝ) :
    polyEvalInt p t = ∑ k ∈ Finset.range (d + 1), (polyAt p k : ℝ) * t ^ k :=
  polyEvalInt_eq_sum_of_le p (d + 1) hd t

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polySub : List ℤ → List ℤ → List ℤ
  | [], b => b.map (- ·)
  | a, [] => a
  | a :: as, b :: bs => (a - b) :: polySub as bs

def polyScale (c : ℤ) (a : List ℤ) : List ℤ :=
  a.map (fun x => c * x)

def polyMulAux (b : List ℤ) : List ℤ → List ℤ
  | [] => []
  | [a] => polyScale a b
  | a :: as => polyAdd (polyScale a b) (0 :: polyMulAux b as)

def polyMul (a b : List ℤ) : List ℤ :=
  if b.isEmpty then [] else polyMulAux b a

theorem polyEvalInt_nil (t : ℝ) : polyEvalInt [] t = 0 := by
  simp [polyEvalInt]

theorem polyEvalInt_cons (a : ℤ) (as : List ℤ) (t : ℝ) :
    polyEvalInt (a :: as) t = (a : ℝ) + t * polyEvalInt as t := by
  unfold polyEvalInt
  rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
  simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ']
  ring

theorem polyEvalInt_map_neg (b : List ℤ) (t : ℝ) :
    polyEvalInt (b.map (- ·)) t = - polyEvalInt b t := by
  induction b with
  | nil => simp [polyEvalInt_nil]
  | cons bh bt ih =>
    simp only [List.map_cons, polyEvalInt_cons, ih, Int.cast_neg]
    ring

theorem polyEvalInt_add (a b : List ℤ) (t : ℝ) :
    polyEvalInt (polyAdd a b) t = polyEvalInt a t + polyEvalInt b t := by
  induction a generalizing b with
  | nil => simp [polyAdd, polyEvalInt_nil]
  | cons ah at_ ih =>
    cases b with
    | nil => simp [polyAdd, polyEvalInt_nil]
    | cons bh bt =>
      simp only [polyAdd, polyEvalInt_cons, ih bt, Int.cast_add]
      ring

theorem polyEvalInt_sub (a b : List ℤ) (t : ℝ) :
    polyEvalInt (polySub a b) t = polyEvalInt a t - polyEvalInt b t := by
  induction a generalizing b with
  | nil => simp [polySub, polyEvalInt_nil, polyEvalInt_map_neg]
  | cons ah at_ ih =>
    cases b with
    | nil => simp [polySub, polyEvalInt_nil]
    | cons bh bt =>
      simp only [polySub, polyEvalInt_cons, ih bt, Int.cast_sub]
      ring

theorem polyEvalInt_scale (c : ℤ) (a : List ℤ) (t : ℝ) :
    polyEvalInt (polyScale c a) t = (c : ℝ) * polyEvalInt a t := by
  induction a with
  | nil => simp [polyScale, polyEvalInt_nil]
  | cons ah at_ ih =>
    simp only [polyScale, List.map_cons, polyEvalInt_cons, Int.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem polyEvalInt_mulAux (b a : List ℤ) (t : ℝ) :
    polyEvalInt (polyMulAux b a) t = polyEvalInt a t * polyEvalInt b t := by
  induction a with
  | nil => simp [polyMulAux, polyEvalInt_nil]
  | cons ah at_ ih =>
    cases at_ with
    | nil =>
      simp only [polyMulAux, polyEvalInt_scale, polyEvalInt_cons, polyEvalInt_nil]
      ring
    | cons ah2 at2 =>
      simp only [polyMulAux, polyEvalInt_add, polyEvalInt_scale, polyEvalInt_cons, ih,
        Int.cast_zero, zero_add]
      ring

theorem polyEvalInt_mul (a b : List ℤ) (t : ℝ) :
    polyEvalInt (polyMul a b) t = polyEvalInt a t * polyEvalInt b t := by
  unfold polyMul
  cases hb : b.isEmpty with
  | true =>
    have hb' : b = [] := List.isEmpty_iff.mp hb
    subst hb'
    simp [polyEvalInt_nil]
  | false =>
    exact polyEvalInt_mulAux b a t

def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => polyMul (polyPow p k) p

theorem polyEvalInt_pow (p : List ℤ) (k : ℕ) (t : ℝ) :
    polyEvalInt (polyPow p k) t = (polyEvalInt p t) ^ k := by
  induction k with
  | zero => simp [polyPow, polyEvalInt]
  | succ k ih => rw [polyPow, polyEvalInt_mul, ih, pow_succ]

/-- Helper for factoring out `t^2` from an abstract `List ℤ` whose first two coefficients vanish. -/
theorem polyEvalInt_drop2 (sp : List ℤ) (d : ℕ) (hz0 : polyAt sp 0 = 0) (hz1 : polyAt sp 1 = 0)
    (hlen : (sp.drop 2).length ≤ d + 1) (t : ℝ) :
    polyEvalInt sp t = t ^ 2 * polyEvalInt (sp.drop 2) t := by
  have hsp_len : sp.length ≤ d + 3 := by
    have : (sp.drop 2).length = sp.length - 2 := List.length_drop
    omega
  rw [polyEvalInt_eq_sum_of_le sp (d + 3) hsp_len,
      polyEvalInt_eq_sum_of_le (sp.drop 2) (d + 1) hlen, Finset.mul_sum]
  have hsplit :
      ∑ k ∈ Finset.range (d + 3), (polyAt sp k : ℝ) * t ^ k =
        (polyAt sp 0 : ℝ) * t ^ 0 + (polyAt sp 1 : ℝ) * t ^ 1 +
        ∑ m ∈ Finset.range (d + 1), (polyAt sp (m + 2) : ℝ) * t ^ (m + 2) := by
    rw [show d + 3 = 2 + (d + 1) by omega, Finset.sum_range_add]
    have h2 : ∑ k ∈ Finset.range 2, (polyAt sp k : ℝ) * t ^ k =
        (polyAt sp 0 : ℝ) * t ^ 0 + (polyAt sp 1 : ℝ) * t ^ 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [h2]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [add_comm 2 m]
  rw [hsplit, hz0, hz1]
  simp only [Int.cast_zero, zero_mul, add_zero, zero_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hget : polyAt (sp.drop 2) m = polyAt sp (m + 2) := by
    simp [polyAt, List.getD_eq_getElem?_getD, List.getElem?_drop, add_comm]
  rw [hget, pow_add]
  ring

/-- Product of `if P i then f i else 0` over a `Fintype`. -/
theorem prod_ite_zero_univ {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (f : ι → ℝ) :
    ∏ i : ι, (if P i then f i else (0 : ℝ)) = if ∀ i, P i then ∏ i : ι, f i else 0 := by
  by_cases h : ∀ i, P i
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i, ¬ P i := by
      by_contra hno
      exact h fun i => by_contra fun hi => hno ⟨i, hi⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Distributivity of product of sums over `Fintype.piFinset`. -/
theorem sum_piFinset_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (s : ∀ i, Finset (α i)) (f : ∀ i, α i → ℝ) :
    ∑ g ∈ Fintype.piFinset s, ∏ i : ι, f i (g i) = ∏ i : ι, ∑ x ∈ s i, f i x := by
  have h1 : ∀ i : ι, ∑ x ∈ s i, f i x = ∑ x : α i, if x ∈ s i then f i x else 0 := by
    intro i
    have hs : s i = Finset.univ.filter (fun x : α i => x ∈ s i) := by ext x; simp
    conv_lhs => rw [hs]
    exact Finset.sum_filter (fun x : α i => x ∈ s i) (f i)
  simp_rw [h1]
  rw [Fintype.prod_sum]
  simp_rw [prod_ite_zero_univ]
  rw [← Finset.sum_filter]
  congr 1
  ext g
  simp [Fintype.mem_piFinset]

end CubicGirth
