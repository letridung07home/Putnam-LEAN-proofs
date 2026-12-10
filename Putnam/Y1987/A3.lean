import Putnam.Common

/-!
# Putnam 1987 — A3

Statement:
  \item[A--3]
  For all real $x$, the real-valued function $y=f(x)$ satisfies
  \[ y'' - 2y' + y = 2e^x. \]
  \begin{enumerate}
  \item[(a)] If $f(x)>0$ for all real $x$, must $f'(x) > 0$ for all real
  $x$? Explain.
  \item[(b)] If $f'(x)>0$ for all real $x$, must $f(x) > 0$ for all real
  $x$? Explain.
  \end{enumerate}

Answer: (a) no — `f x = (x^2 + 1) * Real.exp x` solves the equation and is
positive everywhere, but `f'(-1) = 0`; (b) yes.

Formalization: `SolvesODE f g h` says that `f` has derivative `g`, that `g` has
derivative `h`, and that `h - 2 * g + f = 2 e^x` at every real `x`.  The general
solution is `f x = (x^2 + a x + b) e^x`: for `u = f e^{-x}` one has `u'' = 2`,
so `u - x^2` has zero second derivative and is affine.  Part (b) then reduces to
a quadratic inequality: `f' = (x^2 + (a+2)x + (a+b)) e^x > 0` forces
`x^2 + (a+2)x + (a+b) > 0` everywhere, and evaluating at the vertex gives
`b > a^2/4 + 1`, hence `x^2 + a x + b ≥ b - a^2/4 > 0`.
-/

namespace Putnam.Y1987.A3

/-- The hypothesis of the problem: `f` has derivative `g` and second derivative
`h` everywhere, and `f'' - 2 f' + f = 2 e^x` at every real `x`. -/
def SolvesODE (f g h : ℝ → ℝ) : Prop :=
  (∀ x, HasDerivAt f (g x) x) ∧ (∀ x, HasDerivAt g (h x) x) ∧
    ∀ x, h x - 2 * g x + f x = 2 * Real.exp x

/-- The general solution of `y'' - 2 y' + y = 2 e^x` is `y = (x^2 + a x + b) e^x`.

For `u = f e^{-x}` the equation gives `u'' = 2`; then `u - x^2` has vanishing
second derivative, hence (twice) has constant derivative, hence is affine. -/
lemma putnam_1987_a3_aux1 {f g h : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hode : ∀ x, h x - 2 * g x + f x = 2 * Real.exp x) :
    ∃ a b : ℝ, ∀ x, f x = (x ^ 2 + a * x + b) * Real.exp x := by
  have hderiv_neg (x : ℝ) : deriv (fun y : ℝ => Real.exp (-y)) x = -Real.exp (-x) := by
    rw [show (fun y : ℝ => Real.exp (-y)) = Real.exp ∘ Neg.neg from rfl]
    rw [deriv_comp]
    · simp
    · fun_prop
    · fun_prop
  have hnegexp (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x :=
    (by fun_prop : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-y)) x).hasDerivAt.congr_deriv
      (hderiv_neg x)
  -- `u = f e^{-x}` has first derivative `(f' - f) e^{-x}` ...
  have h1 (x : ℝ) :
      HasDerivAt (fun y : ℝ => f y * Real.exp (-y)) ((g x - f x) * Real.exp (-x)) x := by
    have h := (hf x).mul (hnegexp x)
    refine h.congr_deriv ?_
    ring
  -- ... and second derivative `(f'' - 2 f' + f) e^{-x} = 2`.
  have h2 (x : ℝ) :
      HasDerivAt (fun y : ℝ => (g y - f y) * Real.exp (-y))
        ((h x - 2 * g x + f x) * Real.exp (-x)) x := by
    have h := ((hg x).sub (hf x)).mul (hnegexp x)
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hdv (x : ℝ) : deriv (fun y : ℝ => (g y - f y) * Real.exp (-y)) x
      = (h x - 2 * g x + f x) * Real.exp (-x) := (h2 x).deriv
  -- `s = u - x^2` has vanishing second derivative, so its derivative is constant.
  set s : ℝ → ℝ := fun y => f y * Real.exp (-y) - y ^ 2 with hs_def
  have hs1 (x : ℝ) :
      HasDerivAt s ((g x - f x) * Real.exp (-x) - 2 * x) x := by
    rw [hs_def]
    have h := (h1 x).sub (hasDerivAt_pow 2 x)
    refine h.congr_deriv ?_
    ring
  have hds (x : ℝ) : deriv s x = (g x - f x) * Real.exp (-x) - 2 * x := (hs1 x).deriv
  have hdiff_s : Differentiable ℝ s := by
    rw [hs_def]
    intro x
    exact ((hf x).differentiableAt.mul (by fun_prop)).sub (by fun_prop)
  have hd2s (x : ℝ) : deriv (deriv s) x = 0 := by
    have hs_eq : deriv s = fun y => (g y - f y) * Real.exp (-y) - 2 * y := funext hds
    have hsub := deriv_sub (x := x) (f := fun y : ℝ => (g y - f y) * Real.exp (-y))
      (g := fun y : ℝ => 2 * y)
      (((hg x).differentiableAt.sub (hf x).differentiableAt).mul (by fun_prop)) (by fun_prop)
    rw [hs_eq, show deriv (fun y : ℝ => (g y - f y) * Real.exp (-y) - 2 * y) x
        = deriv (fun y : ℝ => (g y - f y) * Real.exp (-y)) x
          - deriv (fun y : ℝ => 2 * y) x from hsub]
    rw [hdv x, hode x]
    have hx : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [mul_assoc, hx, mul_one]
    simp
  have hdiff_ds : Differentiable ℝ (deriv s) := by
    rw [show deriv s = fun y => (g y - f y) * Real.exp (-y) - 2 * y from funext hds]
    intro x
    exact (((hg x).differentiableAt.sub (hf x).differentiableAt).mul (by fun_prop)).sub
      (by fun_prop)
  have hconst : ∀ x, deriv s x = deriv s 0 := by
    intro x
    exact is_const_of_deriv_eq_zero hdiff_ds hd2s x 0
  -- Subtracting the linear part of `s` leaves a constant: `s x = c x + d`.
  set t : ℝ → ℝ := fun y => s y - deriv s 0 * y with ht_def
  have hdiff_t : Differentiable ℝ t := by
    rw [ht_def]
    intro x
    exact (hdiff_s x).sub (by fun_prop)
  have hdt (x : ℝ) : deriv t x = 0 := by
    have ht_eq : t = fun y => s y - deriv s 0 * y := ht_def
    have hsub := deriv_sub (x := x) (f := s) (g := fun y : ℝ => deriv s 0 * y)
      (hdiff_s x) (by fun_prop)
    rw [ht_eq, show deriv (fun y : ℝ => s y - deriv s 0 * y) x
        = deriv s x - deriv (fun y : ℝ => deriv s 0 * y) x from hsub]
    rw [show deriv (fun y : ℝ => deriv s 0 * y) x = deriv s 0 from by simp, hconst x]
    ring
  have hconst_t : ∀ x, t x = t 0 := by
    intro x
    exact is_const_of_deriv_eq_zero hdiff_t hdt x 0
  have ht0 : ∀ x, s x = deriv s 0 * x + t 0 := by
    intro x
    have h := hconst_t x
    rw [ht_def] at h ⊢
    linarith
  refine ⟨deriv s 0, t 0, fun x => ?_⟩
  have hkey : f x * Real.exp (-x) = x ^ 2 + deriv s 0 * x + t 0 := by
    have h := ht0 x
    rw [hs_def] at h
    linarith
  have hexp : Real.exp (-x) * Real.exp x = 1 := by
    rw [mul_comm, ← Real.exp_add]
    simp
  calc f x = (f x * Real.exp (-x)) * Real.exp x := by rw [mul_assoc, hexp, mul_one]
    _ = (x ^ 2 + deriv s 0 * x + t 0) * Real.exp x := by rw [hkey]

/-- If the derivative `(x^2 + (a+2)x + (a+b)) e^x` of the general solution is
positive everywhere, then the factor `x^2 + a x + b` of the solution itself is
positive at every point. -/
lemma putnam_1987_a3_aux2 {a b x : ℝ}
    (hpos : ∀ x, 0 < (x ^ 2 + (a + 2) * x + (a + b)) * Real.exp x) :
    0 < x ^ 2 + a * x + b := by
  set d : ℝ := (a + 2) / 2 with hd
  have hK : 0 < a + b - d ^ 2 := by
    have h1 := hpos (-d)
    have h2 : 0 < (-d) ^ 2 + (a + 2) * (-d) + (a + b) :=
      pos_of_mul_pos_left h1 (le_of_lt (Real.exp_pos (-d)))
    have h3 : (-d) ^ 2 + (a + 2) * (-d) + (a + b) = a + b - d ^ 2 := by
      rw [hd]
      ring
    linarith
  have hb : 0 < b - a ^ 2 / 4 := by
    have h3 : b - a ^ 2 / 4 = (a + b - d ^ 2) + 1 := by
      rw [hd]
      ring
    linarith
  have hsq : x ^ 2 + a * x + b = (x + a / 2) ^ 2 + (b - a ^ 2 / 4) := by ring
  nlinarith [sq_nonneg (x + a / 2)]

/-- Part (a): `f = (x^2+1) e^x` is a solution which is positive everywhere, but
`f' = (x+1)^2 e^x` vanishes at `x = -1`.  So `f > 0` does not force `f' > 0`. -/
theorem putnam_1987_a3_a :
    ∃ f g h : ℝ → ℝ, SolvesODE f g h ∧ (∀ x, 0 < f x) ∧ ¬ ∀ x, 0 < g x := by
  refine ⟨fun y => (y ^ 2 + 1) * Real.exp y, fun y => (y + 1) ^ 2 * Real.exp y,
    fun y => (y ^ 2 + 4 * y + 3) * Real.exp y, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).add (hasDerivAt_const (x := x) (c := (1 : ℝ)))
      refine h.congr_deriv ?_
      ring
    have h2 := h1.mul (Real.hasDerivAt_exp x)
    refine h2.congr_deriv ?_
    ring
  · intro x
    have h1 : HasDerivAt (fun y : ℝ => (y + 1) ^ 2) (2 * (x + 1)) x := by
      have h := (hasDerivAt_id (x := x)).add (hasDerivAt_const (x := x) (c := (1 : ℝ)))
      have h2 := h.pow 2
      refine h2.congr_deriv ?_
      simp only [Pi.add_apply, id_eq]
      ring
    have h2 := h1.mul (Real.hasDerivAt_exp x)
    refine h2.congr_deriv ?_
    ring
  · intro x
    have hbracket : (x ^ 2 + 4 * x + 3) - 2 * ((x + 1) ^ 2) + (x ^ 2 + 1) = 2 := by ring
    calc (x ^ 2 + 4 * x + 3) * Real.exp x - 2 * ((x + 1) ^ 2 * Real.exp x)
          + (x ^ 2 + 1) * Real.exp x
        = ((x ^ 2 + 4 * x + 3) - 2 * ((x + 1) ^ 2) + (x ^ 2 + 1)) * Real.exp x := by ring
      _ = 2 * Real.exp x := by rw [hbracket]
  · intro x
    exact mul_pos (by positivity) (Real.exp_pos x)
  · intro h
    have h1 := h (-1)
    simp at h1

/-- Part (b): if `f' > 0` everywhere, then `f > 0` everywhere. -/
theorem putnam_1987_a3_b :
    ∀ f g h : ℝ → ℝ, SolvesODE f g h → (∀ x, 0 < g x) → ∀ x, 0 < f x := by
  intro f g h hsol hpos
  obtain ⟨hf, hg, hode⟩ := hsol
  obtain ⟨a, b, hfab⟩ := putnam_1987_a3_aux1 hf hg hode
  have hf_eq : f = fun y => (y ^ 2 + a * y + b) * Real.exp y := funext hfab
  have hderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ => (y ^ 2 + a * y + b) * Real.exp y)
        ((x ^ 2 + (a + 2) * x + (a + b)) * Real.exp x) x := by
    have hq : HasDerivAt (fun y : ℝ => y ^ 2 + a * y + b) (2 * x + a) x := by
      have h := ((hasDerivAt_pow 2 x).add (hasDerivAt_const_mul (c := a) (x := x))).add
        (hasDerivAt_const (x := x) (c := b))
      refine h.congr_deriv ?_
      ring
    have h := hq.mul (Real.hasDerivAt_exp x)
    refine h.congr_deriv ?_
    ring
  have hg_eq : ∀ x, g x = (x ^ 2 + (a + 2) * x + (a + b)) * Real.exp x := by
    intro x
    have h1 : HasDerivAt f (g x) x := hf x
    rw [hf_eq] at h1
    exact ((hderiv x).unique h1).symm
  intro x
  have hq : 0 < x ^ 2 + a * x + b :=
    putnam_1987_a3_aux2 (a := a) (b := b) (x := x) (fun y => by rw [← hg_eq y]; exact hpos y)
  rw [hf_eq]
  exact mul_pos hq (Real.exp_pos x)

/-- **Putnam 1987 A3.**  For solutions of `y'' - 2y' + y = 2e^x`:
(a) `f > 0` everywhere does not force `f' > 0` everywhere (counterexample
`f = (x^2+1)e^x`); (b) `f' > 0` everywhere does force `f > 0` everywhere. -/
theorem putnam_1987_a3 :
    (∃ f g h : ℝ → ℝ, SolvesODE f g h ∧ (∀ x, 0 < f x) ∧ ¬ ∀ x, 0 < g x) ∧
      (∀ f g h : ℝ → ℝ, SolvesODE f g h → (∀ x, 0 < g x) → ∀ x, 0 < f x) :=
  ⟨putnam_1987_a3_a, putnam_1987_a3_b⟩

end Putnam.Y1987.A3
