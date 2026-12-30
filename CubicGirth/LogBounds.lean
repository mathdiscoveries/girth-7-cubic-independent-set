module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Pure-kernel two-sided rational bounds on `Real.log` via the `atanh` series

For `0 ≤ y < 1`, the function `f(y) = Real.log ((1 + y) / (1 - y))` satisfies
`f'(y) = 2 / (1 - y^2) = 2 * ∑_{m < K} y^(2m) + 2 * y^(2K) / (1 - y^2)`.
Applying the Mean Value Theorem on `[0, y]` yields two-sided bounds of arbitrary precision,
rational when `y` is rational:
`2 * ∑_{m < K} y^(2m+1) / (2m+1) ≤ log ((1 + y) / (1 - y)) ≤ 2 * ∑_{m < K} y^(2m+1) / (2m+1) + 2 * y^(2K+1) / ((2K+1) * (1 - y^2))`.
-/

/-- Partial sum `2 * ∑_{m < K} y^(2m+1) / (2m+1)` for `log ((1 + y) / (1 - y))`. -/
noncomputable def atanhLogSum (K : ℕ) (y : ℝ) : ℝ :=
  2 * ∑ m ∈ Finset.range K, y ^ (2 * m + 1) / (2 * m + 1 : ℝ)

private theorem hasDerivAt_atanhLogSum (K : ℕ) (y : ℝ) :
    HasDerivAt (atanhLogSum K) (2 * ∑ m ∈ Finset.range K, y ^ (2 * m)) y := by
  unfold atanhLogSum
  have hsum :
      HasDerivAt (fun x => ∑ m ∈ Finset.range K, x ^ (2 * m + 1) / (2 * m + 1 : ℝ))
        (∑ m ∈ Finset.range K, y ^ (2 * m)) y := by
    refine HasDerivAt.fun_sum (u := Finset.range K) ?_
    intro m _
    have h1 : HasDerivAt (fun x : ℝ => x ^ (2 * m + 1))
        (((2 * m + 1 : ℕ) : ℝ) * y ^ (2 * m)) y := by
      simpa using hasDerivAt_pow (2 * m + 1) y
    have h2 := h1.div_const ((2 * m + 1 : ℕ) : ℝ)
    convert h2 using 1
    · ext x; simp [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    · have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
  exact hsum.const_mul 2

private theorem hasDerivAt_log_one_add_div_one_sub {y : ℝ} (hy1 : -1 < y) (hy2 : y < 1) :
    HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - y ^ 2)) y := by
  have hp : 0 < 1 + y := by linarith
  have hm : 0 < 1 - y := by linarith
  have h1 : HasDerivAt (fun x => 1 + x) 1 y := by
    simpa using (hasDerivAt_id y).const_add 1
  have h2 : HasDerivAt (fun x => 1 - x) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 1
  have hdiv : HasDerivAt (fun x => (1 + x) / (1 - x))
      ((1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) y :=
    h1.div h2 (ne_of_gt hm)
  have hlog := hdiv.log (ne_of_gt (div_pos hp hm))
  convert hlog using 1
  have hne1 : 1 - y ≠ 0 := ne_of_gt hm
  have hne2 : 1 + y ≠ 0 := ne_of_gt hp
  have hne3 : 1 - y ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private theorem geom_rem_identity (K : ℕ) (y : ℝ) (hy : 1 - y ^ 2 ≠ 0) :
    2 / (1 - y ^ 2) - 2 * ∑ m ∈ Finset.range K, y ^ (2 * m) =
      2 * y ^ (2 * K) / (1 - y ^ 2) := by
  have hsum : (∑ m ∈ Finset.range K, (y ^ 2) ^ m) * (1 - y ^ 2) = 1 - (y ^ 2) ^ K := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hpow : ∀ m : ℕ, (y ^ 2) ^ m = y ^ (2 * m) := fun m => (pow_mul y 2 m).symm
  simp_rw [hpow] at hsum
  field_simp [hy]
  linarith [hsum]

/-- Lower bound: `atanhLogSum K y ≤ Real.log ((1 + y) / (1 - y))` for `0 ≤ y < 1`. -/
theorem atanhLogSum_le_log (K : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    atanhLogSum K y ≤ Real.log ((1 + y) / (1 - y)) := by
  let g : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - atanhLogSum K x
  have hderiv : ∀ x ∈ Set.Icc 0 y,
      HasDerivAt g (2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : -1 < x := by linarith [hx.1]
    have hx2 : x < 1 := lt_of_le_of_lt hx.2 hy1
    have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx2]
    have hd := (hasDerivAt_log_one_add_div_one_sub hx1 hx2).sub (hasDerivAt_atanhLogSum K x)
    rwa [geom_rem_identity K x hne] at hd
  have hmono : MonotoneOn g (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx2 : x < 1 := lt_of_lt_of_le hx.2 (le_of_lt hy1)
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx2]
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx0 _)) (le_of_lt hden)
  have hle := hmono (Set.left_mem_Icc.mpr hy0) (Set.right_mem_Icc.mpr hy0) hy0
  have hg0 : g 0 = 0 := by
    dsimp [g, atanhLogSum]
    simp [zero_pow (Nat.succ_ne_zero _)]
  rw [hg0] at hle
  dsimp [g] at hle
  linarith

/-- Upper bound: `Real.log ((1 + y) / (1 - y)) ≤ atanhLogSum K y + 2 * y^(2K+1) / ((2K+1)*(1 - y^2))`. -/
theorem log_le_atanhLogSum_add (K : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.log ((1 + y) / (1 - y)) ≤
      atanhLogSum K y + 2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - y ^ 2)) := by
  have hden_y : 0 < 1 - y ^ 2 := by nlinarith
  let g : ℝ → ℝ := fun x =>
    atanhLogSum K x + 2 * x ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - y ^ 2)) -
      Real.log ((1 + x) / (1 - x))
  have hderiv : ∀ x ∈ Set.Icc 0 y,
      HasDerivAt g (2 * x ^ (2 * K) / (1 - y ^ 2) - 2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : -1 < x := by linarith [hx.1]
    have hx2 : x < 1 := lt_of_le_of_lt hx.2 hy1
    have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx2]
    have hrem : HasDerivAt
        (fun z => 2 * z ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - y ^ 2)))
        (2 * x ^ (2 * K) / (1 - y ^ 2)) x := by
      have hp : HasDerivAt (fun z : ℝ => z ^ (2 * K + 1))
          (((2 * K + 1 : ℕ) : ℝ) * x ^ (2 * K)) x := by
        simpa using hasDerivAt_pow (2 * K + 1) x
      have h2 := (hp.const_mul 2).div_const ((2 * K + 1 : ℝ) * (1 - y ^ 2))
      convert h2 using 1
      have hneK : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
      have hneY : 1 - y ^ 2 ≠ 0 := ne_of_gt hden_y
      push_cast
      field_simp
    have hd := ((hasDerivAt_atanhLogSum K x).add hrem).sub
      (hasDerivAt_log_one_add_div_one_sub hx1 hx2)
    convert hd using 1
    have hid := geom_rem_identity K x hne
    linarith
  have hmono : MonotoneOn g (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      have hx2 : x < 1 := lt_of_lt_of_le hx.2 (le_of_lt hy1)
      have hden_x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx2]
      have hle_den : 1 - y ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hnum : 0 ≤ 2 * x ^ (2 * K) := mul_nonneg (by norm_num) (pow_nonneg hx0 _)
      have hdiv : 2 * x ^ (2 * K) / (1 - x ^ 2) ≤ 2 * x ^ (2 * K) / (1 - y ^ 2) :=
        div_le_div_of_nonneg_left hnum hden_y hle_den
      linarith
  have hle := hmono (Set.left_mem_Icc.mpr hy0) (Set.right_mem_Icc.mpr hy0) hy0
  have hg0 : g 0 = 0 := by
    dsimp [g, atanhLogSum]
    simp [zero_pow (Nat.succ_ne_zero _)]
  rw [hg0] at hle
  dsimp [g] at hle
  linarith

/-- Ratio helper: for `0 < q ≤ p`, `p / q = (1 + y) / (1 - y)` where `y = (p - q) / (p + q)`. -/
theorem ratio_eq_one_add_div_one_sub {p q : ℝ} (hq : 0 < q) (hpq : q ≤ p) :
    p / q = (1 + (p - q) / (p + q)) / (1 - (p - q) / (p + q)) := by
  have hpq_pos : 0 < p + q := by linarith
  have hpq_ne : p + q ≠ 0 := ne_of_gt hpq_pos
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have h1 : 1 + (p - q) / (p + q) = (2 * p) / (p + q) := by field_simp [hpq_ne]; ring
  have h2 : 1 - (p - q) / (p + q) = (2 * q) / (p + q) := by field_simp [hpq_ne]; ring
  rw [h1, h2, div_div_div_cancel_right₀ hpq_ne]
  field_simp [hq_ne]

theorem log_div_bounds (K : ℕ) {p q : ℝ} (hq : 0 < q) (hpq : q ≤ p) :
    let y := (p - q) / (p + q)
    atanhLogSum K y ≤ Real.log (p / q) ∧
      Real.log (p / q) ≤ atanhLogSum K y + 2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - y ^ 2)) := by
  intro y
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have hy1 : y < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  rw [ratio_eq_one_add_div_one_sub hq hpq]
  exact ⟨atanhLogSum_le_log K hy0 hy1, log_le_atanhLogSum_add K hy0 hy1⟩

end CubicGirth
