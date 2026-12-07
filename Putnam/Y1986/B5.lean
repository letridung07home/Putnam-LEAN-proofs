import Putnam.Common

/-!
# Putnam 1986 — B5

Statement:
  \item[B--5]
  Let $f(x,y,z) = x^2+y^2+z^2+xyz$. Let $p(x,y,z), q(x,y,z)$, $r(x,y,z)$
  be polynomials with real coefficients satisfying
  \[f(p(x,y,z), q(x,y,z), r(x,y,z)) = f(x,y,z).\]
  Prove or disprove the assertion that the sequence $p,q,r$ consists of
  some permutation of $\pm x, \pm y, \pm z$, where the number of minus
  signs is 0 or 2.

The assertion is **false**.  For fixed `x, y`, the polynomial
`f(x,y,z) = z^2 + (xy) z + (x^2+y^2)` is quadratic in `z` with roots summing
to `-xy`; hence replacing `z` by `-z - xy` leaves `f` unchanged.  Thus

  `(p, q, r) = (x, y, -z - xy)`

is a solution, but `r` has degree two, so it is not `±x`, `±y` or `±z`.

Formalization: `p, q, r` are elements of `MvPolynomial (Fin 3) ℝ`, and
substitution is `MvPolynomial.aeval ![p, q, r]`.  The assertion is encoded by
`IsSignedPerm`; the theorem states its negation.
-/

namespace Putnam.Y1986.B5

open MvPolynomial

/-- `f(x,y,z) = x² + y² + z² + xyz` as a polynomial in three variables. -/
noncomputable def f : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 0 * X 1 * X 2

/-- The first component `x` of the counterexample. -/
noncomputable def P : MvPolynomial (Fin 3) ℝ := X 0

/-- The second component `y` of the counterexample. -/
noncomputable def Q : MvPolynomial (Fin 3) ℝ := X 1

/-- The third component `-z - xy` of the counterexample. -/
noncomputable def R : MvPolynomial (Fin 3) ℝ := -X 2 - X 0 * X 1

/-- The counterexample does satisfy `f(p, q, r) = f`: substituting
`(x, y, -z - xy)` gives
`x² + y² + (z+xy)² - xy(z+xy) = x² + y² + z² + xyz`. -/
lemma comp_eq : aeval ![P, Q, R] f = f := by
  simp only [f, P, Q, R]
  simp only [map_add, map_mul, map_pow, aeval_X, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail]
  ring

/-- The assertion of the problem: `(p, q, r)` is a permutation of
`±x, ±y, ±z`, with an even number of minus signs.  The number of minus signs
being `0` or `2` is expressed by the product of the signs being `1`. -/
def IsSignedPerm (p q r : MvPolynomial (Fin 3) ℝ) : Prop :=
  ∃ e : Equiv.Perm (Fin 3), ∃ c : Fin 3 → ℝ,
    (∀ i, c i = 1 ∨ c i = -1) ∧ c 0 * c 1 * c 2 = 1 ∧
    p = c 0 • X (e 0) ∧ q = c 1 • X (e 1) ∧ r = c 2 • X (e 2)

/-- The counterexample is not of the asserted form.  If `r = c • X j` with
`c = ±1`, evaluating at `(1,1,1)` and `(2,2,2)` would give `c = -2` and
`2c = -6`, a contradiction. -/
lemma not_signed_perm : ¬ IsSignedPerm P Q R := by
  rintro ⟨e, c, _hc, _hprod, _hp, _hq, hr⟩
  have h1 := congrArg (eval (fun _ : Fin 3 => (1 : ℝ))) hr
  have h2 := congrArg (eval (fun _ : Fin 3 => (2 : ℝ))) hr
  simp [R] at h1 h2
  linarith

/-- **Putnam 1986 B5.**  The assertion is false: `(x, y, -z - xy)` satisfies
`f(p, q, r) = f` but is not a signed permutation of the variables. -/
theorem putnam_1986_b5 :
    ¬ ∀ p q r : MvPolynomial (Fin 3) ℝ, aeval ![p, q, r] f = f → IsSignedPerm p q r := by
  intro h
  exact not_signed_perm (h P Q R comp_eq)

end Putnam.Y1986.B5
