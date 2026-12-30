module

public import CubicGirth.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

open Finset

/-! ## Hard-core independence polynomial, occupancy fraction, and MVT integral bound

For any finite simple graph `G` on `Fin n` (`n > 0`), the independence polynomial is
`indepPoly G t = ∑ s ∈ indepSets G, t ^ s.card`. Its logarithmic derivative at `t > 0`
equals `(1 / t) * (∑ v, vertexWeight G v t) / indepPoly G t`. Hence for `0 ≤ a ≤ b`,
any `U` continuous on `[a,b]` and differentiable on `(a,b)` with
`(∑ v, vertexWeight G v t) ≤ n * (t * U' t) * indepPoly G t` on `(a, b)`
yields `(Real.log (indepPoly G b) - Real.log (indepPoly G a)) / n ≤ U b - U a` directly via
the Mean Value Theorem, with no measure-theoretic integration machinery required.
-/

/-- The finset of all independent vertex subsets of `G`. -/
def indepSets {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Finset (Fin n)) :=
  Finset.univ.powerset.filter (fun s : Finset (Fin n) => G.IsIndepSet (s : Set (Fin n)))

theorem card_indepSets {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (indepSets G).card = independentSetCount G := rfl

theorem mem_indepSets {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s : Finset (Fin n)} :
    s ∈ indepSets G ↔ G.IsIndepSet (s : Set (Fin n)) := by
  simp [indepSets]

theorem empty_mem_indepSets {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∅ : Finset (Fin n)) ∈ indepSets G := by
  rw [mem_indepSets]
  simp [SimpleGraph.IsIndepSet]

/-- The independence polynomial `P_G(t) = ∑_{I indep} t^|I|`. -/
def indepPoly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℝ) : ℝ :=
  ∑ s ∈ indepSets G, t ^ s.card

/-- The formal derivative `P_G'(t) = ∑_{I indep} |I| * t^(|I| - 1)`. -/
def indepPolyDeriv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℝ) : ℝ :=
  ∑ s ∈ indepSets G, (s.card : ℝ) * t ^ (s.card - 1)

/-- The total weight of independent sets containing `v`. -/
def vertexWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (t : ℝ) : ℝ :=
  ∑ s ∈ indepSets G, if v ∈ s then t ^ s.card else 0

theorem indepPoly_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    indepPoly G 0 = 1 := by
  unfold indepPoly
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp
  · intro s _ hs
    have hpos : s.card ≠ 0 := by
      intro h0
      exact hs (Finset.card_eq_zero.mp h0)
    exact zero_pow hpos
  · intro h
    exact absurd (empty_mem_indepSets G) h

theorem indepPoly_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    indepPoly G 1 = (independentSetCount G : ℝ) := by
  simp [indepPoly, card_indepSets]

theorem indepPoly_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 ≤ t) : 0 < indepPoly G t := by
  unfold indepPoly
  have hmem := empty_mem_indepSets G
  have h1 : (1 : ℝ) ≤ ∑ s ∈ indepSets G, t ^ s.card := by
    calc
      (1 : ℝ) = t ^ (∅ : Finset (Fin n)).card := by simp
      _ ≤ ∑ s ∈ indepSets G, t ^ s.card :=
        Finset.single_le_sum (fun s _ => pow_nonneg ht s.card) hmem
  linarith

theorem hasDerivAt_indepPoly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : ℝ) : HasDerivAt (indepPoly G) (indepPolyDeriv G t) t := by
  unfold indepPoly indepPolyDeriv
  simpa using HasDerivAt.fun_sum (u := indepSets G)
    (fun s _ => hasDerivAt_pow s.card t)

theorem hasDerivAt_log_indepPoly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x => Real.log (indepPoly G x)) (indepPolyDeriv G t / indepPoly G t) t :=
  (hasDerivAt_indepPoly G t).log (ne_of_gt (indepPoly_pos G ht))

theorem continuousOn_log_indepPoly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun x => Real.log (indepPoly G x)) (Set.Icc a b) := by
  intro x hx
  exact (hasDerivAt_log_indepPoly G (le_trans ha hx.1)).continuousAt.continuousWithinAt

theorem sum_vertexWeight_eq_mul_deriv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : ℝ) :
    ∑ v : Fin n, vertexWeight G v t = t * indepPolyDeriv G t := by
  unfold vertexWeight indepPolyDeriv
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro s _
  have hinner :
      (∑ v : Fin n, if v ∈ s then t ^ s.card else (0 : ℝ)) = (s.card : ℝ) * t ^ s.card := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter (fun v : Fin n => v ∈ s)) = s := by
      ext v
      simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [hinner]
  cases hc : s.card with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    ring

/-- For `n > 0` and `0 ≤ a ≤ b`, if `U` is continuous on `[a, b]` with derivative `U'`
on `(a, b)` satisfying `∑ v, vertexWeight G v t ≤ n * (t * U' t) * indepPoly G t` for all
`t ∈ (a, b)`, then `(log P_G(b) - log P_G(a)) / n ≤ U b - U a`. -/
theorem log_indepPoly_sub_div_le {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (U U' : ℝ → ℝ) (hUcont : ContinuousOn U (Set.Icc a b))
    (hUderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt U (U' t) t)
    (hbound : ∀ t ∈ Set.Ioo a b,
      ∑ v : Fin n, vertexWeight G v t ≤ (n : ℝ) * (t * U' t) * indepPoly G t) :
    (Real.log (indepPoly G b) - Real.log (indepPoly G a)) / (n : ℝ) ≤ U b - U a := by
  let g : ℝ → ℝ := fun x => U x - Real.log (indepPoly G x) / (n : ℝ)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcont : ContinuousOn g (Set.Icc a b) :=
    hUcont.sub ((continuousOn_log_indepPoly G ha).div_const (n : ℝ))
  have hmono : MonotoneOn g (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 ≤ t := le_trans ha (le_of_lt ht.1)
      have h1 := hUderiv t ht
      have h2 := (hasDerivAt_log_indepPoly G ht0).div_const (n : ℝ)
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htpos : 0 < t := lt_of_le_of_lt ha ht.1
      have h1 := hUderiv t ht
      have h2 := (hasDerivAt_log_indepPoly G (le_of_lt htpos)).div_const (n : ℝ)
      have hsub : HasDerivAt g (U' t - indepPolyDeriv G t / indepPoly G t / (n : ℝ)) t := h1.sub h2
      rw [hsub.deriv]
      have hP : 0 < indepPoly G t := indepPoly_pos G (le_of_lt htpos)
      have hb := hbound t ht
      rw [sum_vertexWeight_eq_mul_deriv] at hb
      have hden : 0 < t * ((n : ℝ) * indepPoly G t) := by positivity
      have hmul : indepPolyDeriv G t / indepPoly G t / (n : ℝ) ≤ U' t := by
        rw [div_div, div_le_iff₀ (by positivity)]
        have h' : t * indepPolyDeriv G t ≤ t * (U' t * (indepPoly G t * (n : ℝ))) := by
          linarith
        exact le_of_mul_le_mul_left h' htpos
      linarith
  have hle : g a ≤ g b := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  dsimp [g] at hle
  rw [sub_div]
  linarith

/-- Specialization to a polynomial antiderivative on `[0, b]` where `u(t) = t * ∑_{p} c_p t^p`. -/
theorem log_indepPoly_head_le {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {b : ℝ} (hb : 0 ≤ b) {m : ℕ} (c : Fin m → ℝ)
    (hbound : ∀ t ∈ Set.Ioo 0 b,
      ∑ v : Fin n, vertexWeight G v t ≤
        (n : ℝ) * (t * ∑ p : Fin m, c p * t ^ p.val) * indepPoly G t) :
    Real.log (indepPoly G b) / (n : ℝ) ≤
      ∑ p : Fin m, c p * b ^ (p.val + 1) / (p.val + 1 : ℝ) := by
  let U : ℝ → ℝ := fun x => ∑ p : Fin m, c p * x ^ (p.val + 1) / (p.val + 1 : ℝ)
  let U' : ℝ → ℝ := fun x => ∑ p : Fin m, c p * x ^ p.val
  have hderiv : ∀ x : ℝ, HasDerivAt U (U' x) x := by
    intro x
    have hterm : ∀ p : Fin m,
        HasDerivAt (fun y => c p * y ^ (p.val + 1) / (p.val + 1 : ℝ)) (c p * x ^ p.val) x := by
      intro p
      have hp : ((p.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 : HasDerivAt (fun y : ℝ => y ^ (p.val + 1))
          (((p.val + 1 : ℕ) : ℝ) * x ^ p.val) x := by
        simpa using hasDerivAt_pow (p.val + 1) x
      have h2 := (h1.const_mul (c p)).div_const ((p.val + 1 : ℕ) : ℝ)
      convert h2 using 1
      · ext y; simp [Nat.cast_add, Nat.cast_one]
      · push_cast; field_simp
    simpa [U, U'] using HasDerivAt.fun_sum (u := Finset.univ) (fun p _ => hterm p)
  have hsub := log_indepPoly_sub_div_le hn G le_rfl hb U U'
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => hderiv x) hbound
  have hU0 : U 0 = 0 := by
    dsimp [U]
    refine Finset.sum_eq_zero ?_
    intro p _
    simp [zero_pow (Nat.succ_ne_zero p.val)]
  rw [indepPoly_zero, Real.log_one, sub_zero, hU0, sub_zero] at hsub
  exact hsub

/-- Specialization to a degree-4 direct polynomial `u(t) = u0 + u1*t + u2*t^2 + u3*t^3 + u4*t^4`
on `[a, b]` with `0 < a ≤ b`. -/
theorem log_indepPoly_interval_deg4_le {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (u0 u1 u2 u3 u4 : ℝ)
    (hbound : ∀ t ∈ Set.Ioo a b,
      ∑ v : Fin n, vertexWeight G v t ≤
        (n : ℝ) * (u0 + u1 * t + u2 * t ^ 2 + u3 * t ^ 3 + u4 * t ^ 4) * indepPoly G t) :
    (Real.log (indepPoly G b) - Real.log (indepPoly G a)) / (n : ℝ) ≤
      u0 * Real.log (b / a) + u1 * (b - a) + u2 * (b ^ 2 - a ^ 2) / 2 +
        u3 * (b ^ 3 - a ^ 3) / 3 + u4 * (b ^ 4 - a ^ 4) / 4 := by
  let U : ℝ → ℝ := fun x =>
    u0 * Real.log x + u1 * x + u2 * x ^ 2 / 2 + u3 * x ^ 3 / 3 + u4 * x ^ 4 / 4
  let U' : ℝ → ℝ := fun x => u0 / x + u1 + u2 * x + u3 * x ^ 2 + u4 * x ^ 3
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt U (U' x) x := by
    intro x hx
    have h0 : HasDerivAt (fun y => u0 * Real.log y) (u0 / x) x := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log (ne_of_gt hx)).const_mul u0
    have h1 : HasDerivAt (fun y => u1 * y) u1 x := by
      simpa using (hasDerivAt_id x).const_mul u1
    have h2 : HasDerivAt (fun y => u2 * y ^ 2 / 2) (u2 * x) x := by
      have h := ((hasDerivAt_pow 2 x).const_mul u2).div_const (2 : ℝ)
      convert h using 1; ring
    have h3 : HasDerivAt (fun y => u3 * y ^ 3 / 3) (u3 * x ^ 2) x := by
      have h := ((hasDerivAt_pow 3 x).const_mul u3).div_const (3 : ℝ)
      convert h using 1; ring
    have h4 : HasDerivAt (fun y => u4 * y ^ 4 / 4) (u4 * x ^ 3) x := by
      have h := ((hasDerivAt_pow 4 x).const_mul u4).div_const (4 : ℝ)
      convert h using 1; ring
    exact (((h0.add h1).add h2).add h3).add h4
  have hsub := log_indepPoly_sub_div_le hn G (le_of_lt ha) hab U U'
    (fun x hx => (hderiv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (lt_trans ha hx.1))
    (by
      intro t ht
      have htpos : 0 < t := lt_trans ha ht.1
      have htu : t * U' t = u0 + u1 * t + u2 * t ^ 2 + u3 * t ^ 3 + u4 * t ^ 4 := by
        dsimp [U']; field_simp
      rw [htu]
      exact hbound t ht)
  have hlog : Real.log b - Real.log a = Real.log (b / a) :=
    (Real.log_div (ne_of_gt (lt_of_lt_of_le ha hab)) (ne_of_gt ha)).symm
  have hUb :
      U b - U a =
        u0 * Real.log (b / a) + u1 * (b - a) + u2 * (b ^ 2 - a ^ 2) / 2 +
          u3 * (b ^ 3 - a ^ 3) / 3 + u4 * (b ^ 4 - a ^ 4) / 4 := by
    dsimp [U]
    rw [← hlog]
    ring
  rwa [hUb] at hsub

end CubicGirth
