import Putnam.Common

/-!
# Putnam 1985 — A6

Statement:
  \item[A--6]
  If $p(x)= a_0 + a_1 x + \cdots + a_m x^m$ is a polynomial with real
  coefficients $a_i$, then set
  \[
  \Gamma(p(x)) = a_0^2 + a_1^2 + \cdots + a_m^2.
  \]
  Let $F(x) = 3x^2+7x+2$. Find, with proof, a polynomial $g(x)$ with
  real coefficients such that
  \begin{enumerate}
  \item[(i)] $g(0)=1$, and
  \item[(ii)] $\Gamma(f(x)^n) = \Gamma(g(x)^n)$
  \end{enumerate}
  for every integer $n \geq 1$.

Answer: $g(x) = 6x^2 + 5x + 1 = (1+2x)(1+3x)$.

The proof uses the reversed polynomial $p^*(x) = x^{\deg p} p(1/x)$.
Its coefficient at $x^{\deg p}$ in $p p^*$ is $\Gamma(p)$, and
$(p^n)^* = (p^*)^n$, so $\Gamma(p^n)$ is the coefficient of
$x^{n \deg p}$ in $(p p^*)^n$.  Here
\[
  f(x)f^*(x) = g(x)g^*(x) = 6x^4+35x^3+62x^2+35x+6,
\]
which gives the result for every $n$.
-/

namespace Putnam.Y1985.A6

noncomputable section

open Polynomial
open scoped BigOperators

/-- $f(x) = 3x^2 + 7x + 2$. -/
def putnam_1985_a6_f : Polynomial ℝ := (3 * X + 7) * X + 2

/-- The answer: $g(x) = 6x^2 + 5x + 1 = (1+2x)(1+3x)$. -/
def putnam_1985_a6_g : Polynomial ℝ := (6 * X + 5) * X + 1

/-- $\Gamma(p)$ is the sum of the squares of the coefficients of $p$. -/
def putnam_1985_a6_Gamma (p : Polynomial ℝ) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i)^2

lemma putnam_1985_a6_aux_reverse_one : (1 : Polynomial ℝ).reverse = 1 := by
  change reverse (C (1 : ℝ)) = C 1
  exact Polynomial.reverse_C 1

/-- The middle coefficient of $p p^*$, where $p^* = $ `p.reverse`, is $\Gamma(p)$. -/
lemma putnam_1985_a6_aux_Gamma_eq_coeff_mul_reverse (p : Polynomial ℝ) :
    putnam_1985_a6_Gamma p = (p * p.reverse).coeff p.natDegree := by
  rw [Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold putnam_1985_a6_Gamma
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  have hi_le : i ≤ p.natDegree := Nat.le_of_lt_succ hi
  rw [Polynomial.coeff_reverse]
  have hrev : (Polynomial.revAt p.natDegree) (p.natDegree - i) = i := by
    change (if p.natDegree - i ≤ p.natDegree
      then p.natDegree - (p.natDegree - i) else p.natDegree - i) = i
    simp only [Nat.sub_le, ↓reduceIte]
    exact Nat.sub_sub_self hi_le
  rw [hrev]
  ring

/-- Reversal commutes with powers of a nonzero polynomial. -/
lemma putnam_1985_a6_aux_reverse_pow (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∀ n : ℕ, (p^n).reverse = (p.reverse)^n
  | 0 => by exact putnam_1985_a6_aux_reverse_one
  | n + 1 => by
      rw [pow_succ, pow_succ]
      rw [Polynomial.reverse_mul]
      · rw [putnam_1985_a6_aux_reverse_pow p hp n]
      · rw [Polynomial.leadingCoeff_pow]
        exact mul_ne_zero (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hp))
          (Polynomial.leadingCoeff_ne_zero.mpr hp)

/-- $\Gamma(p^n)$ is read off from the $n$-th power of $p p^*$. -/
lemma putnam_1985_a6_aux_Gamma_pow_eq_coeff (p : Polynomial ℝ) (hp : p ≠ 0) (n : ℕ) :
    putnam_1985_a6_Gamma (p^n) =
      ((p * p.reverse)^n).coeff (n * p.natDegree) := by
  rw [putnam_1985_a6_aux_Gamma_eq_coeff_mul_reverse (p^n)]
  rw [putnam_1985_a6_aux_reverse_pow p hp n]
  rw [← mul_pow]
  rw [Polynomial.natDegree_pow]

/-- A quadratic written in Horner form is nonzero when its leading coefficient is. -/
lemma putnam_1985_a6_aux_inner_ne_zero (a1 a2 : ℝ) (ha2 : a2 ≠ 0) :
    (C a2 * X + C a1 : Polynomial ℝ) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff 1) h
  norm_num at hc
  exact ha2 hc

/-- The reversal of a quadratic $a_2 x^2 + a_1 x + a_0$ is $a_0 x^2 + a_1 x + a_2$. -/
lemma putnam_1985_a6_aux_reverse_quad (a0 a1 a2 : ℝ) (ha2 : a2 ≠ 0) :
    (((C a2 * X + C a1) * X + C a0) : Polynomial ℝ).reverse =
      (C a0 * X + C a1) * X + C a2 := by
  have hnd_inner : (C a2 * X + C a1 : Polynomial ℝ).natDegree = 1 := by
    compute_degree; assumption
  have hnd_monomial : (C a2 * X : Polynomial ℝ).natDegree = 1 := by
    compute_degree; assumption
  have hrev_monomial : (C a2 * X : Polynomial ℝ).reverse = C a2 := by
    rw [Polynomial.reverse_mul_X]
    exact Polynomial.reverse_C a2
  have hnd_main : ((C a2 * X + C a1) * X : Polynomial ℝ).natDegree = 2 := by
    rw [Polynomial.natDegree_mul (putnam_1985_a6_aux_inner_ne_zero a1 a2 ha2) X_ne_zero]
    rw [hnd_inner]
    simp
  rw [Polynomial.reverse_add_C]
  rw [hnd_main]
  rw [Polynomial.reverse_mul_X]
  rw [show C a2 * X + C a1 = C a1 + C a2 * X by ring]
  rw [Polynomial.reverse_C_add]
  rw [hnd_monomial]
  rw [hrev_monomial]
  ring_nf

lemma putnam_1985_a6_aux_f_rev :
    putnam_1985_a6_f.reverse = (2 * X + 7) * X + 3 := by
  change ((C 3 * X + C 7) * X + C 2 : Polynomial ℝ).reverse =
    (C 2 * X + C 7) * X + C 3
  exact putnam_1985_a6_aux_reverse_quad 2 7 3 (by norm_num)

lemma putnam_1985_a6_aux_g_rev :
    putnam_1985_a6_g.reverse = (1 * X + 5) * X + 6 := by
  change ((C 6 * X + C 5) * X + C 1 : Polynomial ℝ).reverse =
    (C 1 * X + C 5) * X + C 6
  exact putnam_1985_a6_aux_reverse_quad 1 5 6 (by norm_num)

lemma putnam_1985_a6_aux_f_natDegree : putnam_1985_a6_f.natDegree = 2 := by
  change (((C 3 * X + C 7) * X + C 2 : Polynomial ℝ).natDegree) = 2
  compute_degree <;> norm_num

lemma putnam_1985_a6_aux_g_natDegree : putnam_1985_a6_g.natDegree = 2 := by
  change (((C 6 * X + C 5) * X + C 1 : Polynomial ℝ).natDegree) = 2
  compute_degree <;> norm_num

lemma putnam_1985_a6_aux_f_ne : putnam_1985_a6_f ≠ 0 := by
  intro h
  have hfnd := putnam_1985_a6_aux_f_natDegree
  rw [h, Polynomial.natDegree_zero] at hfnd
  norm_num at hfnd

lemma putnam_1985_a6_aux_g_ne : putnam_1985_a6_g ≠ 0 := by
  intro h
  have hgnd := putnam_1985_a6_aux_g_natDegree
  rw [h, Polynomial.natDegree_zero] at hgnd
  norm_num at hgnd

/-- $f f^* = g g^* = 6x^4 + 35x^3 + 62x^2 + 35x + 6$. -/
lemma putnam_1985_a6_aux_prod_eq :
    putnam_1985_a6_f * putnam_1985_a6_f.reverse =
      putnam_1985_a6_g * putnam_1985_a6_g.reverse := by
  rw [putnam_1985_a6_aux_f_rev, putnam_1985_a6_aux_g_rev]
  simp [putnam_1985_a6_f, putnam_1985_a6_g]
  ring_nf

lemma putnam_1985_a6_aux_Gamma_f_pow (n : ℕ) :
    putnam_1985_a6_Gamma (putnam_1985_a6_f^n) =
      ((putnam_1985_a6_f * putnam_1985_a6_f.reverse)^n).coeff (2*n) := by
  rw [putnam_1985_a6_aux_Gamma_pow_eq_coeff putnam_1985_a6_f
        putnam_1985_a6_aux_f_ne n, putnam_1985_a6_aux_f_natDegree, Nat.mul_comm]

lemma putnam_1985_a6_aux_Gamma_g_pow (n : ℕ) :
    putnam_1985_a6_Gamma (putnam_1985_a6_g^n) =
      ((putnam_1985_a6_g * putnam_1985_a6_g.reverse)^n).coeff (2*n) := by
  rw [putnam_1985_a6_aux_Gamma_pow_eq_coeff putnam_1985_a6_g
        putnam_1985_a6_aux_g_ne n, putnam_1985_a6_aux_g_natDegree, Nat.mul_comm]

lemma putnam_1985_a6_aux_Gamma_eq (n : ℕ) :
    putnam_1985_a6_Gamma (putnam_1985_a6_f^n) =
      putnam_1985_a6_Gamma (putnam_1985_a6_g^n) := by
  rw [putnam_1985_a6_aux_Gamma_f_pow n, putnam_1985_a6_aux_Gamma_g_pow n,
    putnam_1985_a6_aux_prod_eq]

theorem putnam_1985_a6 :
    ∃ g : Polynomial ℝ, g.eval 0 = 1 ∧
      ∀ n : ℕ, 1 ≤ n →
        putnam_1985_a6_Gamma (putnam_1985_a6_f^n) =
          putnam_1985_a6_Gamma (g^n) := by
  refine ⟨putnam_1985_a6_g, ?_, ?_⟩
  · simp [putnam_1985_a6_g]
  · intro n hn
    exact putnam_1985_a6_aux_Gamma_eq n

end

end Putnam.Y1985.A6
