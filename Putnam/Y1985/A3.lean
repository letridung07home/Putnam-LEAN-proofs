import Putnam.Common

/-!
# Putnam 1985 — A3

Statement:
  \item[A--3]
  Let $d$ be a real number. For each integer $m \geq 0$, define a
  sequence $\{a_m(j)\}$, $j=0,1,2,\dots$ by the condition
  \begin{align*}
  a_m(0) &= d/2^m, \\
  a_m(j+1) &= (a_m(j))^2 + 2a_m(j), \qquad j \geq 0.
  \end{align*}
  Evaluate $\lim_{n \to \infty} a_n(n)$.

The answer is $e^d - 1$. Adding $1$ to the recurrence turns it into squaring:
$(a_m(j) + 1)_{j \ge 0}$ satisfies $b_{j+1} = b_j^2$, hence
$a_m(j) = (1 + d/2^m)^{2^j} - 1$. Thus $a_n(n) = (1 + d/2^n)^{2^n} - 1$,
which tends to $e^d - 1$ by the standard limit defining the exponential.
-/

namespace Putnam.Y1985.A3

/-- The sequence `a_m(j)` of the problem, as a recursive function of `j`. -/
noncomputable def putnam_1985_a3_seq (d : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => d / (2 : ℝ) ^ m
  | j + 1 => (putnam_1985_a3_seq d m j) ^ 2 + 2 * putnam_1985_a3_seq d m j

/-- Closed form: `a_m(j) = (1 + d/2^m)^(2^j) - 1`. The successor step uses
    `(b - 1)^2 + 2(b - 1) = b^2 - 1` with `b = (1 + d/2^m)^(2^j)`. -/
lemma putnam_1985_a3_seq_eq (d : ℝ) (m j : ℕ) :
    putnam_1985_a3_seq d m j = (1 + d / (2 : ℝ) ^ m) ^ (2 ^ j) - 1 := by
  induction j with
  | zero => simp [putnam_1985_a3_seq]
  | succ j ih =>
      rw [putnam_1985_a3_seq, ih]
      rw [show 2 ^ (j + 1) = 2 ^ j * 2 by rw [pow_succ]]
      rw [pow_mul]
      ring

/-- `lim_{n→∞} a_n(n) = e^d - 1`. We compose the standard limit
    `(1 + d/k)^k → e^d` with the subsequence `k = 2^n → ∞` and subtract `1`. -/
theorem putnam_1985_a3 (d : ℝ) :
    Filter.Tendsto (fun n : ℕ => putnam_1985_a3_seq d n n)
      Filter.atTop (nhds (Real.exp d - 1)) := by
  have hexp := Real.tendsto_one_add_div_pow_exp d
  have hp : Filter.Tendsto (fun n : ℕ => 2 ^ n) Filter.atTop (Filter.atTop : Filter ℕ) :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hcomp := hexp.comp hp
  have hconst : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have hlim := hcomp.sub hconst
  simpa [putnam_1985_a3_seq_eq, Nat.cast_pow] using hlim

end Putnam.Y1985.A3
