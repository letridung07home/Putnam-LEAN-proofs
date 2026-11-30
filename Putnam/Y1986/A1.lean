import Putnam.Common

/-!
# Putnam 1986 — A1

Statement:
  \item[A--1]
  Find, with explanation, the maximum value of $f(x)=x^3-3x$ on the
  set of all real numbers $x$ satisfying $x^4+36\leq 13x^2$.


The answer is $18$. The constraint is equivalent to $4 \le x^2 \le 9$, so
$x \in [-3,-2] \cup [2,3]$, and on these intervals $x^3 - 3x$ is increasing;
the maximum is $f(3) = 18$.

The proof avoids calculus: the constraint implies $x \le 3$ (else
$(x^2-4)(x^2-9) > 0$), and
$$x^3 - 3x - 18 = (x-3)(x^2+3x+6) \le 0$$
since $x^2+3x+6 > 0$ for every real $x$. Equality holds at $x = 3$, which
satisfies the constraint. The result is expressed as
`IsGreatest (f '' S) 18`, i.e. $18$ is attained and is an upper bound.
-/

namespace Putnam.Y1986.A1

/-- The constraint implies `x ≤ 3`. Indeed the constraint says
    `(x^2 - 4)(x^2 - 9) ≤ 0`; if `x > 3` then `x^2 > 9`, making both factors
    positive, a contradiction. -/
lemma putnam_1986_a1_aux1 (x : ℝ) (hx : x ^ 4 + 36 ≤ 13 * x ^ 2) : x ≤ 3 := by
  have hfac : (x ^ 2 - 4) * (x ^ 2 - 9) ≤ 0 := by
    nlinarith [hx]
  by_contra hnot
  have hx3 : 3 < x := lt_of_not_ge hnot
  have hx9 : 9 < x ^ 2 := by
    nlinarith [sq_nonneg (x - 3)]
  have hpos : 0 < (x ^ 2 - 4) * (x ^ 2 - 9) := by
    exact mul_pos (by nlinarith) (by nlinarith)
  linarith

/-- For every `x ≤ 3` we have `x^3 - 3x ≤ 18`, because
    `x^3 - 3x - 18 = (x-3)(x^2+3x+6)`, the first factor is nonpositive, and
    `x^2+3x+6 > 0` (as `4(x^2+3x+6) = (2x+3)^2 + 15`). -/
lemma putnam_1986_a1_aux2 (x : ℝ) (hx : x ≤ 3) : x ^ 3 - 3 * x ≤ 18 := by
  have hquad : 0 < x ^ 2 + 3 * x + 6 := by
    nlinarith [sq_nonneg (2 * x + 3)]
  have hprod : (x - 3) * (x ^ 2 + 3 * x + 6) ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hquad)
  nlinarith [hprod]

/-- The maximum value of `x^3 - 3x` on `{x | x^4 + 36 ≤ 13x^2}` is `18`,
    attained at `x = 3`. -/
theorem putnam_1986_a1 :
    IsGreatest ((fun x : ℝ => x ^ 3 - 3 * x) '' {x : ℝ | x ^ 4 + 36 ≤ 13 * x ^ 2}) 18 := by
  constructor
  · refine ⟨3, ?_, ?_⟩
    · norm_num
    · norm_num
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact putnam_1986_a1_aux2 x (putnam_1986_a1_aux1 x hx)

end Putnam.Y1986.A1
