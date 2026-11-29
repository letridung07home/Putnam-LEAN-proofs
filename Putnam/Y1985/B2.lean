import Putnam.Common

/-!
# Putnam 1985 — B2

Statement:
  \item[B--2]
  Define polynomials $f_n(x)$ for $n \geq 0$ by $f_0(x)=1$, $f_n(0)=0$
  for $n \geq 1$, and
  \[
  \frac{d}{dx} f_{n+1}(x) = (n+1)f_n(x+1)
  \]
  for $n \geq 0$. Find, with proof, the explicit factorization of
  $f_{100}(1)$ into powers of distinct primes.


The answer is $f_{100}(1) = 101^{99}$, and since $101$ is prime this is already
the factorization into powers of distinct primes.

The closed form is $f_n(x) = x (x+n)^{n-1}$ for $n \ge 1$ (the Abel
polynomials). It satisfies $f_0 = 1$, $f_{n+1}(0) = 0$, and
$f_{n+1}'(x) = (n+1)(x+1)(x+n+1)^{n-1} = (n+1) f_n(x+1)$. Since a polynomial
is determined by its derivative and its constant coefficient, these
conditions have a unique solution, so the problem's sequence is exactly this
one. The polynomials are formalized over `ℕ`, where all the coefficients are
nonnegative and `Nat.factorization` applies directly to the value.
-/

namespace Putnam.Y1985.B2

open Polynomial

/-- The closed form of the polynomials: `f 0 = 1` and `f (n+1) = X (X + n+1)^n`,
    i.e. `f_n(x) = x (x+n)^(n-1)` for `n ≥ 1`. -/
noncomputable def putnam_1985_b2_f : ℕ → Polynomial ℕ
  | 0 => 1
  | n + 1 => X * (X + C (n + 1)) ^ n

/-- `f_{n+1}'(x) = (n+1) f_n(x+1)`. -/
lemma putnam_1985_b2_f_derivative (n : ℕ) :
    (putnam_1985_b2_f (n + 1)).derivative =
      C (n + 1) * (putnam_1985_b2_f n).comp (X + C 1) := by
  cases n with
  | zero =>
      simp [putnam_1985_b2_f]
  | succ n =>
      simp [putnam_1985_b2_f, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp]
      ring

/-- `f_{n+1}(0) = 0`. -/
lemma putnam_1985_b2_f_eval_zero (n : ℕ) : (putnam_1985_b2_f (n + 1)).eval 0 = 0 := by
  simp [putnam_1985_b2_f]

/-- A polynomial over `ℕ` is determined by its derivative and its constant
    coefficient: cancelling `k+1 ≠ 0` in the `k`-th coefficient identity. -/
lemma putnam_1985_b2_eq_of_derivative_eq {p q : Polynomial ℕ}
    (hder : p.derivative = q.derivative) (h0 : p.eval 0 = q.eval 0) : p = q := by
  ext k
  cases k with
  | zero =>
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, h0]
  | succ k =>
      have hc := congrArg (fun r : Polynomial ℕ => r.coeff k) hder
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hc
      exact mul_right_cancel₀ (by omega : (k : ℕ) + 1 ≠ 0) hc

/-- The three defining conditions determine the sequence uniquely. -/
lemma putnam_1985_b2_unique (g : ℕ → Polynomial ℕ)
    (hg0 : g 0 = 1)
    (hgeval : ∀ n, (g (n + 1)).eval 0 = 0)
    (hgderiv : ∀ n, (g (n + 1)).derivative =
        C (n + 1) * (g n).comp (X + C 1)) :
    ∀ n, g n = putnam_1985_b2_f n := by
  intro n
  induction n with
  | zero => exact hg0
  | succ n ih =>
      apply putnam_1985_b2_eq_of_derivative_eq
      · rw [hgderiv n, putnam_1985_b2_f_derivative n, ih]
      · rw [hgeval n, putnam_1985_b2_f_eval_zero n]

lemma putnam_1985_b2_value : (putnam_1985_b2_f 100).eval 1 = (101 : ℕ) ^ 99 := by
  norm_num [putnam_1985_b2_f]

/-- The value of the polynomial sequence defined in the problem. -/
lemma putnam_1985_b2_of_recurrence (g : ℕ → Polynomial ℕ)
    (hg0 : g 0 = 1)
    (hgeval : ∀ n, (g (n + 1)).eval 0 = 0)
    (hgderiv : ∀ n, (g (n + 1)).derivative =
        C (n + 1) * (g n).comp (X + C 1)) :
    (g 100).eval 1 = (101 : ℕ) ^ 99 := by
  rw [putnam_1985_b2_unique g hg0 hgeval hgderiv 100]
  exact putnam_1985_b2_value

lemma putnam_1985_b2_prime : Nat.Prime 101 := by
  norm_num

theorem putnam_1985_b2 :
    (putnam_1985_b2_f 100).eval 1 = 101 ^ 99 ∧
    Nat.factorization ((putnam_1985_b2_f 100).eval 1) = Finsupp.single 101 99 := by
  constructor
  · exact putnam_1985_b2_value
  · rw [putnam_1985_b2_value, Nat.factorization_pow]
    rw [Nat.Prime.factorization putnam_1985_b2_prime]
    ext p
    by_cases hp : p = 101 <;> simp [hp]

end Putnam.Y1985.B2
