import Putnam.Common

/-!
# Putnam 1986 — A3

Statement:
  \item[A--3]
  Evaluate $\sum_{n=0}^\infty \mathrm{Arccot}(n^2+n+1)$, where
  $\mathrm{Arccot}\,t$ for $t \geq 0$ denotes the number $\theta$ in the
  interval $0 < \theta \leq \pi/2$ with $\cot \theta = t$.

The answer is `π / 2`. The key telescoping identity is
`arccot (n^2+n+1) = arctan (n+1) - arctan n`, which follows from
`arctan_add` applied to `-n` and `n+1`. Partial sums therefore equal
`arctan N → π/2`.
-/

namespace Putnam.Y1986.A3

open Filter

/-- Mathlib has no `arccot`; for `t ≥ 0` this is the unique `θ ∈ (0, π/2]`
    with `cot θ = t`. -/
noncomputable def arccot (t : ℝ) : ℝ := Real.pi / 2 - Real.arctan t

/-- The local `arccot` satisfies the defining property from the problem. -/
lemma putnam_1986_a3_arccot_spec (t : ℝ) (ht : 0 ≤ t) :
    0 < arccot t ∧ arccot t ≤ Real.pi / 2 ∧ Real.cot (arccot t) = t := by
  have hlt : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  have hge : 0 ≤ Real.arctan t := (Real.arctan_nonneg).2 ht
  have hcot : Real.cot (arccot t) = t := by
    rw [arccot, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  exact ⟨by dsimp [arccot]; linarith, by dsimp [arccot]; linarith, hcot⟩

/-- `arccot (n^2+n+1) = arctan (n+1) - arctan n`. -/
lemma putnam_1986_a3_aux1 (n : ℕ) :
    arccot ((n : ℝ) ^ 2 + n + 1) = Real.arctan ((n : ℝ) + 1) - Real.arctan (n : ℝ) := by
  let t : ℝ := (n : ℝ) ^ 2 + n + 1
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hxy : (-(n : ℝ)) * ((n : ℝ) + 1) < 1 := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hn1 : 0 ≤ (n : ℝ) + 1 := by positivity
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn1) zero_lt_one
  have h := Real.arctan_add (x := -(n : ℝ)) (y := (n : ℝ) + 1) hxy
  rw [Real.arctan_neg] at h
  have hnum : -(n : ℝ) + ((n : ℝ) + 1) = 1 := by ring
  have hden : 1 - (-(n : ℝ)) * ((n : ℝ) + 1) = t := by
    dsimp [t]
    ring
  rw [hnum, hden] at h
  have hinv : Real.arctan (1 / t) = arccot t := by
    rw [one_div, Real.arctan_inv_of_pos ht]
    rfl
  change arccot t = Real.arctan ((n : ℝ) + 1) - Real.arctan (n : ℝ)
  rw [← hinv, ← h]
  ring

/-- The partial sums telescope: `∑_{n<N} arccot(n^2+n+1) = arctan N`. -/
lemma putnam_1986_a3_aux2 (N : ℕ) :
    (∑ n ∈ Finset.range N, arccot ((n : ℝ) ^ 2 + n + 1)) = Real.arctan (N : ℝ) := by
  induction N with
  | zero => simp [Real.arctan_zero]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, putnam_1986_a3_aux1]
      norm_num

theorem putnam_1986_a3 :
    (∑' n : ℕ, arccot ((n : ℝ) ^ 2 + n + 1)) = Real.pi / 2 := by
  have hnonneg : ∀ n : ℕ, 0 ≤ arccot ((n : ℝ) ^ 2 + n + 1) := by
    intro n
    exact le_of_lt (putnam_1986_a3_arccot_spec _ (by positivity)).1
  have harctan : Tendsto (fun N : ℕ => Real.arctan (N : ℝ)) atTop (nhds (Real.pi / 2)) := by
    exact (tendsto_nhdsWithin_iff.mp
      (Real.tendsto_arctan_atTop.comp tendsto_natCast_atTop_atTop)).1
  have htend : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, arccot ((n : ℝ) ^ 2 + n + 1))
      atTop (nhds (Real.pi / 2)) := by
    convert harctan using 1
    ext N
    exact putnam_1986_a3_aux2 N
  have hsum : HasSum (fun n : ℕ => arccot ((n : ℝ) ^ 2 + n + 1)) (Real.pi / 2) :=
    (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).2 htend
  exact hsum.tsum_eq

end Putnam.Y1986.A3
