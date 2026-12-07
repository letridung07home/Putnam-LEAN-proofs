import Putnam.Common

/-!
# Putnam 1986 — B4

Statement:
  \item[B--4]
  For a positive real number $r$, let $G(r)$ be the minimum value of
  $|r - \sqrt{m^2+2n^2}|$ for all integers $m$ and $n$. Prove or disprove
  the assertion that $\lim_{r\to\infty} G(r)$ exists and equals $0$.

The assertion is **true**.  The point is that the integers of the form
`m^2 + 2 n^2` are dense enough near `r ^ 2` at the scale `O(√r)`: given
`r ≥ 1`, take `n = ⌊r/√2⌋`, so that `2 n^2 ≤ r^2` with
`t = r^2 - 2 n^2 ≤ 2√2 r`, and then take `m = ⌊√t + 1/2⌋`.  Rounding
`√t` to `m` costs only `|m^2 - t| ≤ √t + 1/4 ≤ 2√r + 1/4`, hence

  `|r - √(m^2 + 2n^2)| = |r^2 - (m^2 + 2n^2)| / (r + √(m^2 + 2n^2))`
  `                     ≤ (2√r + 1/4) / r ≤ 4/√r → 0`.

Since always `G(r) ≥ 0`, the squeeze `0 ≤ G(r) ≤ 4/√r` gives
`Tendsto G atTop (𝓝 0)`.
-/

namespace Putnam.Y1986.B4

open Filter
open scoped Topology

/-- `G r` is the minimum of `|r - √(m² + 2n²)|` over all integers `m, n`
(written as an `iInf`, which is the minimum because the values are bounded
below by `0`). -/
noncomputable def G (r : ℝ) : ℝ :=
  ⨅ p : ℤ × ℤ, |r - Real.sqrt ((p.1 : ℝ) ^ 2 + 2 * (p.2 : ℝ) ^ 2)|

/-- For `r ≥ 1` the elementary bound `(2√r + 1/4)/r ≤ 4/√r` holds. -/
lemma putnam_1986_b4_aux1 (r : ℝ) (hr : 1 ≤ r) :
    (2 * Real.sqrt r + 1 / 4) / r ≤ 4 / Real.sqrt r := by
  have hrpos : (0:ℝ) < r := by linarith
  have hw1 : (1:ℝ) ≤ Real.sqrt r := by
    have h := Real.sqrt_le_sqrt hr
    simpa using h
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hrpos.le
  rw [div_le_iff₀ hrpos]
  have h4 : 4 / Real.sqrt r * r = 4 * Real.sqrt r := by
    field_simp
    nlinarith [hsq]
  rw [h4]
  nlinarith [hsq, hw1]

/-- `G` is nonnegative, since it is the infimum of absolute values. -/
lemma putnam_1986_b4_aux2 (r : ℝ) : 0 ≤ G r :=
  le_ciInf fun _ => abs_nonneg _

/-- The key estimate: for `r ≥ 1` one can choose integers `m, n` with
`|r - √(m² + 2n²)| ≤ 4/√r`.  Hence `G r ≤ 4/√r`. -/
lemma putnam_1986_b4_aux3 (r : ℝ) (hr : 1 ≤ r) : G r ≤ 4 / Real.sqrt r := by
  have hrpos : (0:ℝ) < r := by linarith
  have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← sq, Real.sq_sqrt (by norm_num)]
  -- `n = ⌊r/√2⌋`, so that `√2 n ≤ r < √2 (n+1)`.
  set n : ℤ := ⌊r / Real.sqrt 2⌋ with hn
  have hn_le : (n:ℝ) ≤ r / Real.sqrt 2 := by
    rw [hn]; exact Int.floor_le _
  have hn_lt : r / Real.sqrt 2 < (n:ℝ) + 1 := by
    rw [hn]; exact Int.lt_floor_add_one _
  have hsqrt2n_le : Real.sqrt 2 * (n:ℝ) ≤ r := by
    have h := mul_le_mul_of_nonneg_left hn_le h2pos.le
    calc Real.sqrt 2 * (n:ℝ) ≤ Real.sqrt 2 * (r / Real.sqrt 2) := h
      _ = r := by field_simp
  have hr_lt : r < Real.sqrt 2 * ((n:ℝ) + 1) := by
    have h := mul_lt_mul_of_pos_left hn_lt h2pos
    calc r = Real.sqrt 2 * (r / Real.sqrt 2) := by field_simp
      _ < Real.sqrt 2 * ((n:ℝ) + 1) := h
  have hn_nonneg : (0:ℝ) ≤ (n:ℝ) := by
    have h0 : (0:ℤ) ≤ n := by
      rw [hn]
      exact Int.le_floor.mpr (by positivity)
    exact_mod_cast h0
  -- `t = r² - 2n² ≥ 0` is the leftover square to be matched by `m²`.
  set t : ℝ := r ^ 2 - 2 * (n:ℝ) ^ 2 with ht
  set u : ℝ := Real.sqrt t with hu
  set m : ℤ := ⌊u + 1 / 2⌋ with hm
  have hsq2n : (Real.sqrt 2 * (n:ℝ)) ^ 2 = 2 * (n:ℝ) ^ 2 := by
    rw [mul_pow, pow_two (Real.sqrt 2), h2sq]
  have ha0 : (0:ℝ) ≤ Real.sqrt 2 * (n:ℝ) := mul_nonneg h2pos.le hn_nonneg
  have ht_nonneg : 0 ≤ t := by
    rw [ht, ← hsq2n]
    have hsq_le : (Real.sqrt 2 * (n:ℝ)) ^ 2 ≤ r ^ 2 := by
      have := pow_le_pow_left₀ ha0 hsqrt2n_le 2
      simpa using this
    linarith
  have hu_sq : u ^ 2 = t := by
    rw [hu]; exact Real.sq_sqrt ht_nonneg
  have hu_nonneg : 0 ≤ u := by
    rw [hu]; exact Real.sqrt_nonneg _
  -- `t < √2 · (2r) ≤ 3r`, so `u ≤ 2√r`.
  have ht_le : t ≤ 3 * r := by
    have hdiff_nonneg : 0 ≤ r - Real.sqrt 2 * (n:ℝ) := by linarith
    have hdiff_lt : r - Real.sqrt 2 * (n:ℝ) ≤ Real.sqrt 2 := by linarith
    have hsum_nonneg : 0 ≤ r + Real.sqrt 2 * (n:ℝ) := by linarith
    have hsum_le : r + Real.sqrt 2 * (n:ℝ) ≤ 2 * r := by linarith
    have hteq : t = (r - Real.sqrt 2 * (n:ℝ)) * (r + Real.sqrt 2 * (n:ℝ)) := by
      rw [ht, ← hsq2n]
      ring
    have hprod : (r - Real.sqrt 2 * (n:ℝ)) * (r + Real.sqrt 2 * (n:ℝ))
        ≤ Real.sqrt 2 * (2 * r) :=
      mul_le_mul hdiff_lt hsum_le hsum_nonneg h2pos.le
    have h3 : Real.sqrt 2 * (2 * r) ≤ 3 * r := by
      have hsmall : Real.sqrt 2 < 3 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      nlinarith
    linarith
  have hu_le : u ≤ 2 * Real.sqrt r := by
    have hsr : (0:ℝ) ≤ Real.sqrt r := Real.sqrt_nonneg r
    have hsq2 : (2 * Real.sqrt r) ^ 2 = 4 * r := by
      rw [mul_pow, Real.sq_sqrt hrpos.le]; ring
    have hle : u ^ 2 ≤ (2 * Real.sqrt r) ^ 2 := by
      rw [hu_sq, hsq2]
      linarith
    nlinarith [hu_nonneg, hsr, hle]
  -- Rounding `u` to the nearest integer `m`.
  have hm_close : |(m:ℝ) - u| ≤ 1 / 2 := by
    have hm_le : (m:ℝ) ≤ u + 1 / 2 := by
      rw [hm]; exact Int.floor_le _
    have hm_gt : u + 1 / 2 < (m:ℝ) + 1 := by
      rw [hm]; exact Int.lt_floor_add_one _
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have habs_sq : |((m:ℝ)) ^ 2 - t| ≤ u + 1 / 4 := by
    have hm_sq : ((m:ℝ):ℝ) ^ 2 - t = ((m:ℝ) - u) * ((m:ℝ) + u) := by
      rw [← hu_sq]; ring
    have h1 : |((m:ℝ) - u) * ((m:ℝ) + u)| = |(m:ℝ) - u| * |(m:ℝ) + u| := abs_mul _ _
    have h2 : |(m:ℝ) + u| ≤ 1 / 2 + 2 * u := by
      have h := abs_add_le ((m:ℝ) - u) (2 * u)
      rw [show ((m:ℝ) - u) + 2 * u = (m:ℝ) + u by ring] at h
      have h2u : |2 * u| = 2 * u := by
        rw [abs_of_nonneg]
        linarith
      rw [h2u] at h
      linarith
    have hstep : |(m:ℝ) - u| * |(m:ℝ) + u| ≤ (1 / 2) * (1 / 2 + 2 * u) :=
      mul_le_mul hm_close h2 (abs_nonneg _) (by linarith)
    rw [hm_sq, h1]
    linarith
  have hkey : |r ^ 2 - ((m:ℝ) ^ 2 + 2 * (n:ℝ) ^ 2)| ≤ 2 * Real.sqrt r + 1 / 4 := by
    rw [show r ^ 2 - ((m:ℝ) ^ 2 + 2 * (n:ℝ) ^ 2) = -(((m:ℝ) ^ 2 - t)) by
      rw [ht]; ring]
    rw [abs_neg]
    linarith
  -- `G r` is at most the value at this pair `(m, n)`.
  have hbdd : BddBelow (Set.range fun p : ℤ × ℤ =>
      |r - Real.sqrt ((p.1:ℝ) ^ 2 + 2 * (p.2:ℝ) ^ 2)|) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact abs_nonneg _⟩
  have hG : G r ≤ |r - Real.sqrt ((m:ℝ) ^ 2 + 2 * (n:ℝ) ^ 2)| := by
    rw [G]
    exact ciInf_le hbdd ⟨m, n⟩
  -- Convert the estimate on `r² - (m²+2n²)` into one on the square roots.
  set s : ℝ := Real.sqrt ((m:ℝ) ^ 2 + 2 * (n:ℝ) ^ 2) with hs
  have hs_nonneg : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (m:ℝ) ^ 2 + 2 * (n:ℝ) ^ 2 := by
    rw [hs]; exact Real.sq_sqrt (by positivity)
  have hprod : |r - s| * (r + s) = |r ^ 2 - ((m:ℝ) ^ 2 + 2 * (n:ℝ) ^ 2)| := by
    rw [← hs_sq]
    rw [← abs_of_nonneg (by linarith : (0:ℝ) ≤ r + s), ← abs_mul]
    congr 1
    ring
  have hbound : |r - s| ≤ (2 * Real.sqrt r + 1 / 4) / r := by
    rw [← hprod] at hkey
    rw [le_div_iff₀ hrpos]
    have hmul : |r - s| * r ≤ |r - s| * (r + s) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg (r - s))
    exact hmul.trans hkey
  calc G r ≤ |r - s| := by rw [hs]; exact hG
    _ ≤ (2 * Real.sqrt r + 1 / 4) / r := hbound
    _ ≤ 4 / Real.sqrt r := putnam_1986_b4_aux1 r hr

/-- **Putnam 1986 B4.** The assertion is true: `G(r)` tends to `0` as
`r → ∞`, so the limit exists and equals `0`. -/
theorem putnam_1986_b4 : Tendsto G atTop (𝓝 0) := by
  have htend : Tendsto (fun r : ℝ => 4 / Real.sqrt r) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_sqrt_atTop
    simpa [div_eq_mul_inv] using h.const_mul (4:ℝ)
  refine squeeze_zero' ?_ ?_ htend
  · exact Eventually.of_forall putnam_1986_b4_aux2
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    exact putnam_1986_b4_aux3 r hr

end Putnam.Y1986.B4
