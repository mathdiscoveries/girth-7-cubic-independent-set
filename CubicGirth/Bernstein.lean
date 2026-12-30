module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Exact homogeneous Bernstein positivity certificate on `[A/Q, B/Q]`

For any integer polynomial `P(t) = ∑_{m=0}^d c_m t^m` on `[A/Q, B/Q]` (natural numbers `A, B, Q` with `Q > 0` and `A ≤ B`),
substituting `t = (1 - s) * (A / Q) + s * (B / Q)` (`s ∈ [0, 1]`) and multiplying by `Q^d` gives

  `Q^d * P(t) = ∑_{i=0}^d (∑_{m=0}^d c_m * M(i, m)) * s^i * (1 - s)^(d - i)`

where the non-negative integer Bernstein transfer matrix entry is

  `M(i, m) = Q^(d - m) * ∑_{j ≤ m} if j ≤ i ∧ i - j ≤ d - m then C(m, j) * C(d - m, i - j) * A^(m - j) * B^j else 0`.

Hence checking `0 ≤ ∑_{m=0}^d c_m * M(i, m)` in exact integer arithmetic for all `i ≤ d` proves
`0 ≤ P(t)` for every real `t ∈ [A/Q, B/Q]` with zero floating point and zero division.
-/

/-- Exact non-negative integer entry `M_{A,B,Q,d}(i, m)` expressing `Q^(d - m) (A(1-s) + Bs)^m ((1-s) + s)^(d - m)`
in the unnormalized Bernstein basis `s^i (1 - s)^(d - i)`. -/
def bernsteinEntry (A B Q d i m : ℕ) : ℕ :=
  Q ^ (d - m) *
    ∑ j ∈ Finset.range (m + 1),
      if j ≤ i ∧ i - j ≤ d - m then
        Nat.choose m j * Nat.choose (d - m) (i - j) * A ^ (m - j) * B ^ j
      else 0

/-- Linear-time Pascal row step avoiding exponential `Nat.choose` reduction in pure-kernel `decide`. -/
def nextPascalAux : ℕ → List ℕ → List ℕ
  | prev, [] => [prev]
  | prev, x :: xs => (prev + x) :: nextPascalAux x xs

theorem nextPascalAux_getD (prev : ℕ) (row : List ℕ) (k : ℕ) :
    (nextPascalAux prev row).getD k 0 =
      (match k with | 0 => prev | k' + 1 => row.getD k' 0) + row.getD k 0 := by
  induction row generalizing prev k with
  | nil =>
    cases k with
    | zero => simp [nextPascalAux]
    | succ k' => simp [nextPascalAux]
  | cons x xs ih =>
    cases k with
    | zero => simp [nextPascalAux]
    | succ k' =>
      simp only [nextPascalAux, List.getD_cons_succ]
      rw [ih x k']
      cases k' with
      | zero => simp
      | succ k'' => simp

def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextPascalAux 0 (pascalRow n)

theorem pascalRow_getD (n k : ℕ) : (pascalRow n).getD k 0 = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [pascalRow]
  | succ n ih =>
    rw [pascalRow, nextPascalAux_getD]
    cases k with
    | zero =>
      dsimp only
      rw [ih 0, Nat.choose_zero_right, zero_add, Nat.choose_zero_right]
    | succ k' =>
      dsimp only
      rw [ih k', ih (k' + 1), Nat.choose_succ_succ]

def bernsteinSumFast (A B d i m : ℕ) (rowM rowDM : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    bernsteinSumFast A B d i m rowM rowDM j +
      if j ≤ i ∧ i - j ≤ d - m then
        rowM.getD j 0 * rowDM.getD (i - j) 0 * A ^ (m - j) * B ^ j
      else 0

/-- Polynomial-time pure-kernel equivalent of `bernsteinEntry` using `pascalRow` (zero `Nat.choose`
or `Finset.sum` reduction inside `decide`). -/
def bernsteinEntryFast (A B Q d i m : ℕ) : ℕ :=
  Q ^ (d - m) * bernsteinSumFast A B d i m (pascalRow m) (pascalRow (d - m)) (m + 1)

theorem bernsteinEntryFast_eq (A B Q d i m : ℕ) :
    bernsteinEntryFast A B Q d i m = bernsteinEntry A B Q d i m := by
  unfold bernsteinEntryFast bernsteinEntry
  congr 1
  have hgen : ∀ r : ℕ,
      bernsteinSumFast A B d i m (pascalRow m) (pascalRow (d - m)) r =
        ∑ j ∈ Finset.range r,
          if j ≤ i ∧ i - j ≤ d - m then
            Nat.choose m j * Nat.choose (d - m) (i - j) * A ^ (m - j) * B ^ j
          else 0 := by
    intro r
    induction r with
    | zero => simp [bernsteinSumFast]
    | succ r ih =>
      rw [bernsteinSumFast, ih, Finset.sum_range_succ, pascalRow_getD, pascalRow_getD]
  exact hgen (m + 1)

theorem bernstein_monomial_expansion (A B Q d m : ℕ) (hm : m ≤ d) (s : ℝ) :
    ((Q : ℝ) ^ (d - m)) * ((A : ℝ) * (1 - s) + (B : ℝ) * s) ^ m =
      ∑ i ∈ Finset.range (d + 1),
        (bernsteinEntry A B Q d i m : ℝ) * s ^ i * (1 - s) ^ (d - i) := by
  have h1 : ((A : ℝ) * (1 - s) + (B : ℝ) * s) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * ((B : ℝ) * s) ^ j * ((A : ℝ) * (1 - s)) ^ (m - j) := by
    rw [add_comm ((A : ℝ) * (1 - s)), add_pow]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : (1 : ℝ) =
      ∑ r ∈ Finset.range (d - m + 1),
        (Nat.choose (d - m) r : ℝ) * s ^ r * (1 - s) ^ (d - m - r) := by
    have hs : s + (1 - s) = 1 := by ring
    calc
      (1 : ℝ) = (s + (1 - s)) ^ (d - m) := by rw [hs, one_pow]
      _ = ∑ r ∈ Finset.range (d - m + 1),
            (Nat.choose (d - m) r : ℝ) * s ^ r * (1 - s) ^ (d - m - r) := by
          rw [add_pow]
          exact Finset.sum_congr rfl fun r _ => by ring
  have hprod :
      ((Q : ℝ) ^ (d - m)) * ((A : ℝ) * (1 - s) + (B : ℝ) * s) ^ m =
        ∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (d - m + 1),
          ((Q : ℝ) ^ (d - m) * (Nat.choose m j : ℝ) * (Nat.choose (d - m) r : ℝ) *
            (A : ℝ) ^ (m - j) * (B : ℝ) ^ j) * s ^ (j + r) * (1 - s) ^ (d - (j + r)) := by
    calc
      ((Q : ℝ) ^ (d - m)) * ((A : ℝ) * (1 - s) + (B : ℝ) * s) ^ m
          = ((Q : ℝ) ^ (d - m)) * (((A : ℝ) * (1 - s) + (B : ℝ) * s) ^ m * 1) := by ring
      _ = ((Q : ℝ) ^ (d - m)) *
            ((∑ j ∈ Finset.range (m + 1),
                (Nat.choose m j : ℝ) * ((B : ℝ) * s) ^ j * ((A : ℝ) * (1 - s)) ^ (m - j)) *
             (∑ r ∈ Finset.range (d - m + 1),
                (Nat.choose (d - m) r : ℝ) * s ^ r * (1 - s) ^ (d - m - r))) := by
          rw [h1, ← h2]
      _ = ∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (d - m + 1),
            ((Q : ℝ) ^ (d - m)) *
              (((Nat.choose m j : ℝ) * ((B : ℝ) * s) ^ j * ((A : ℝ) * (1 - s)) ^ (m - j)) *
               ((Nat.choose (d - m) r : ℝ) * s ^ r * (1 - s) ^ (d - m - r))) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
      _ = _ := by
          refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hj hr
          have hexp : m - j + (d - m - r) = d - (j + r) := by omega
          rw [mul_pow, mul_pow, ← hexp, pow_add s j r, pow_add (1 - s) (m - j) (d - m - r)]
          ring
  rw [hprod]
  -- Reindex the right-hand side by swapping sums and collapsing `i = j + r`
  have hrhs :
      ∑ i ∈ Finset.range (d + 1),
        (bernsteinEntry A B Q d i m : ℝ) * s ^ i * (1 - s) ^ (d - i) =
      ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (d + 1),
        if j ≤ i ∧ i - j ≤ d - m then
          ((Q : ℝ) ^ (d - m) * (Nat.choose m j : ℝ) * (Nat.choose (d - m) (i - j) : ℝ) *
            (A : ℝ) ^ (m - j) * (B : ℝ) ^ j) * s ^ i * (1 - s) ^ (d - i)
        else 0 := by
    calc
      ∑ i ∈ Finset.range (d + 1),
          (bernsteinEntry A B Q d i m : ℝ) * s ^ i * (1 - s) ^ (d - i)
          = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (m + 1),
              if j ≤ i ∧ i - j ≤ d - m then
                ((Q : ℝ) ^ (d - m) * (Nat.choose m j : ℝ) * (Nat.choose (d - m) (i - j) : ℝ) *
                  (A : ℝ) ^ (m - j) * (B : ℝ) ^ j) * s ^ i * (1 - s) ^ (d - i)
              else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            unfold bernsteinEntry
            push_cast
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · ring
            · simp
      _ = _ := Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun r => j + r) (fun i => i - j) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range]
    omega
  · intro r _
    omega
  · intro i hi
    rw [Finset.mem_filter] at hi
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    have hsub : j + r - j = r := by omega
    rw [hsub]

/-- Core Bernstein positivity theorem: if every unnormalized integer Bernstein coefficient
`∑_{m ≤ d} c m * bernsteinEntry A B Q d i m` is nonnegative, then `0 ≤ ∑_{m ≤ d} c m * t^m`
for every `t ∈ [A/Q, B/Q]`. -/
theorem poly_nonneg_of_bernstein_nonneg (A B Q d : ℕ) (hQ : 0 < Q) (hAB : A ≤ B)
    (c : ℕ → ℤ)
    (hB : ∀ i ∈ Finset.range (d + 1),
      (0 : ℤ) ≤ ∑ m ∈ Finset.range (d + 1), c m * (bernsteinEntry A B Q d i m : ℤ))
    {t : ℝ} (hta : (A : ℝ) / (Q : ℝ) ≤ t) (htb : t ≤ (B : ℝ) / (Q : ℝ)) :
    0 ≤ ∑ m ∈ Finset.range (d + 1), (c m : ℝ) * t ^ m := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQdpos : (0 : ℝ) < (Q : ℝ) ^ d := pow_pos hQpos d
  by_cases hEq : A = B
  · subst hEq
    have ht : t = (A : ℝ) / (Q : ℝ) := le_antisymm htb hta
    -- Use s = 0
    have hsum :
        (Q : ℝ) ^ d * (∑ m ∈ Finset.range (d + 1), (c m : ℝ) * t ^ m) =
          ∑ i ∈ Finset.range (d + 1),
            ((∑ m ∈ Finset.range (d + 1), c m * (bernsteinEntry A A Q d i m : ℤ)) : ℝ) *
              (0 : ℝ) ^ i * (1 - (0 : ℝ)) ^ (d - i) := by
      rw [Finset.mul_sum]
      calc
        ∑ m ∈ Finset.range (d + 1), (Q : ℝ) ^ d * ((c m : ℝ) * t ^ m)
            = ∑ m ∈ Finset.range (d + 1),
                (c m : ℝ) * ((Q : ℝ) ^ (d - m) * ((A : ℝ) * (1 - 0) + (A : ℝ) * 0) ^ m) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [Finset.mem_range] at hm
              have hmd : m ≤ d := Nat.lt_succ_iff.mp hm
              rw [ht, div_pow]
              have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQpos
              have hsplit : (Q : ℝ) ^ d = (Q : ℝ) ^ (d - m) * (Q : ℝ) ^ m := by
                rw [← pow_add, Nat.sub_add_cancel hmd]
              rw [hsplit]
              field_simp [hQne]
              ring
        _ = ∑ m ∈ Finset.range (d + 1), (c m : ℝ) *
              ∑ i ∈ Finset.range (d + 1),
                (bernsteinEntry A A Q d i m : ℝ) * (0 : ℝ) ^ i * (1 - (0 : ℝ)) ^ (d - i) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [bernstein_monomial_expansion A A Q d m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) 0]
        _ = ∑ i ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
              ((c m : ℝ) * (bernsteinEntry A A Q d i m : ℝ)) * (0 : ℝ) ^ i * (1 - (0 : ℝ)) ^ (d - i) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
        _ = _ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              push_cast
              rfl
    have hnn : 0 ≤ (Q : ℝ) ^ d * (∑ m ∈ Finset.range (d + 1), (c m : ℝ) * t ^ m) := by
      rw [hsum]
      refine Finset.sum_nonneg fun i hi => ?_
      have hBi : (0 : ℝ) ≤ ((∑ m ∈ Finset.range (d + 1), c m * (bernsteinEntry A A Q d i m : ℤ)) : ℝ) := by
        exact_mod_cast hB i hi
      have h0i : (0 : ℝ) ≤ (0 : ℝ) ^ i := pow_nonneg le_rfl i
      have h1i : (0 : ℝ) ≤ (1 - (0 : ℝ)) ^ (d - i) := pow_nonneg (by norm_num) (d - i)
      exact mul_nonneg (mul_nonneg hBi h0i) h1i
    exact nonneg_of_mul_nonneg_right hnn hQdpos
  · have hAltB : (A : ℝ) < (B : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_ne hAB hEq)
    let s : ℝ := (t * (Q : ℝ) - (A : ℝ)) / ((B : ℝ) - (A : ℝ))
    have hs0 : 0 ≤ s := by
      dsimp [s]
      refine div_nonneg ?_ (by linarith)
      have := (div_le_iff₀ hQpos).mp hta
      linarith
    have hs1 : s ≤ 1 := by
      dsimp [s]
      rw [div_le_one (by linarith)]
      have := (le_div_iff₀ hQpos).mp htb
      linarith
    have hQt : t * (Q : ℝ) = (A : ℝ) * (1 - s) + (B : ℝ) * s := by
      dsimp [s]
      have hne : (B : ℝ) - (A : ℝ) ≠ 0 := by linarith
      field_simp [hne]
      ring
    have hsum :
        (Q : ℝ) ^ d * (∑ m ∈ Finset.range (d + 1), (c m : ℝ) * t ^ m) =
          ∑ i ∈ Finset.range (d + 1),
            ((∑ m ∈ Finset.range (d + 1), c m * (bernsteinEntry A B Q d i m : ℤ)) : ℝ) *
              s ^ i * (1 - s) ^ (d - i) := by
      rw [Finset.mul_sum]
      calc
        ∑ m ∈ Finset.range (d + 1), (Q : ℝ) ^ d * ((c m : ℝ) * t ^ m)
            = ∑ m ∈ Finset.range (d + 1),
                (c m : ℝ) * ((Q : ℝ) ^ (d - m) * ((A : ℝ) * (1 - s) + (B : ℝ) * s) ^ m) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [Finset.mem_range] at hm
              have hmd : m ≤ d := Nat.lt_succ_iff.mp hm
              have hsplit : (Q : ℝ) ^ d = (Q : ℝ) ^ (d - m) * (Q : ℝ) ^ m := by
                rw [← pow_add, Nat.sub_add_cancel hmd]
              rw [← hQt, hsplit, mul_pow]
              ring
        _ = ∑ m ∈ Finset.range (d + 1), (c m : ℝ) *
              ∑ i ∈ Finset.range (d + 1),
                (bernsteinEntry A B Q d i m : ℝ) * s ^ i * (1 - s) ^ (d - i) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [bernstein_monomial_expansion A B Q d m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) s]
        _ = ∑ i ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
              ((c m : ℝ) * (bernsteinEntry A B Q d i m : ℝ)) * s ^ i * (1 - s) ^ (d - i) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
        _ = _ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              push_cast
              rfl
    have hnn : 0 ≤ (Q : ℝ) ^ d * (∑ m ∈ Finset.range (d + 1), (c m : ℝ) * t ^ m) := by
      rw [hsum]
      refine Finset.sum_nonneg fun i hi => ?_
      have hBi : (0 : ℝ) ≤ ((∑ m ∈ Finset.range (d + 1), c m * (bernsteinEntry A B Q d i m : ℤ)) : ℝ) := by
        exact_mod_cast hB i hi
      have hsi : (0 : ℝ) ≤ s ^ i := pow_nonneg hs0 i
      have h1si : (0 : ℝ) ≤ (1 - s) ^ (d - i) := pow_nonneg (by linarith) (d - i)
      exact mul_nonneg (mul_nonneg hBi hsi) h1si
    exact nonneg_of_mul_nonneg_right hnn hQdpos

end CubicGirth
