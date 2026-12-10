import Putnam.Common

/-!
# Putnam 1987 — A1

Statement:
  \item[A--1]
  Curves $A,B,C$ and $D$ are defined in the plane as follows:
  \begin{align*}
  A &= \left\{ (x,y): x^2-y^2 = \frac{x}{x^2+y^2} \right\}, \\
  B &= \left\{ (x,y): 2xy + \frac{y}{x^2+y^2} = 3 \right\}, \\
  C &= \left\{ (x,y): x^3-3xy^2+3y=1 \right\}, \\
  D &= \left\{ (x,y): 3x^2 y - 3x - y^3 = 0\right\}.
  \end{align*}
  Prove that $A \cap B = C \cap D$.

Formalization: points of the plane are `ℝ × ℝ` and division is Lean's total
division (`1/0 = 0`), which matches the problem away from the origin; the
origin lies in `A` but not in `B`, and in `D` but not in `C`, so the value of
the undefined fractions there does not affect either intersection.

The proof identifies the plane with `ℂ` via `z = x + i y`.  Then

* `x^2 - y^2 = (z^2).re`, `2xy = (z^2).im`, `x/(x^2+y^2) = (z⁻¹).re`,
  `y/(x^2+y^2) = -(z⁻¹).im`, so `A ∩ B` is the single complex equation
  `z^2 - z⁻¹ = 3i`;
* `(z^3 - 3iz).re = x^3 - 3xy^2 + 3y` and `(z^3 - 3iz).im = 3x^2y - 3x - y^3`,
  so `C ∩ D` is the single equation `z^3 - 3iz = 1`.

Multiplying `z^2 - z⁻¹ = 3i` by `z ≠ 0` gives `z^3 - 3iz - 1 = 0`, and
conversely dividing `z^3 - 3iz = 1` by `z ≠ 0` (which holds since `z = 0` lies
on neither curve) recovers `z^2 - z⁻¹ = 3i`.
-/

open Complex

namespace Putnam.Y1987.A1

/-- Curve `A`. -/
def A : Set (ℝ × ℝ) := {p | p.1 ^ 2 - p.2 ^ 2 = p.1 / (p.1 ^ 2 + p.2 ^ 2)}

/-- Curve `B`. -/
def B : Set (ℝ × ℝ) := {p | 2 * p.1 * p.2 + p.2 / (p.1 ^ 2 + p.2 ^ 2) = 3}

/-- Curve `C`. -/
def C : Set (ℝ × ℝ) := {p | p.1 ^ 3 - 3 * p.1 * p.2 ^ 2 + 3 * p.2 = 1}

/-- Curve `D`. -/
def D : Set (ℝ × ℝ) := {p | 3 * p.1 ^ 2 * p.2 - 3 * p.1 - p.2 ^ 3 = 0}

/-- Membership in `A ∩ B` is the complex equation `z^2 - z⁻¹ = 3i`. -/
lemma putnam_1987_a1_aux1 (x y : ℝ) :
    (x ^ 2 - y ^ 2 = x / (x ^ 2 + y ^ 2) ∧ 2 * x * y + y / (x ^ 2 + y ^ 2) = 3) ↔
      ((x : ℂ) + y * I) ^ 2 - ((x : ℂ) + y * I)⁻¹ = 3 * I := by
  set z : ℂ := (x : ℂ) + y * I with hz
  have hzre : z.re = x := by simp [hz]
  have hzim : z.im = y := by simp [hz]
  have hns : normSq z = x ^ 2 + y ^ 2 := by
    rw [normSq_apply, hzre, hzim]; ring
  have h3Ire : (3 * I : ℂ).re = 0 := by simp
  have h3Iim : (3 * I : ℂ).im = 3 := by simp
  have hre : (z ^ 2 - z⁻¹).re = x ^ 2 - y ^ 2 - x / (x ^ 2 + y ^ 2) := by
    rw [sub_re, inv_re, hns, pow_two, mul_re, hzre, hzim]; ring
  have him : (z ^ 2 - z⁻¹).im = 2 * x * y + y / (x ^ 2 + y ^ 2) := by
    rw [sub_im, inv_im, hns, pow_two, mul_im, hzre, hzim]; ring
  rw [Complex.ext_iff]
  constructor
  · rintro ⟨hA, hB⟩
    exact ⟨by rw [hre, hA, h3Ire]; ring, by rw [him, hB, h3Iim]⟩
  · rintro ⟨h1, h2⟩
    constructor
    · rw [hre, h3Ire] at h1; linarith
    · rw [him, h3Iim] at h2; linarith

/-- `z^2 - z⁻¹ = 3i` is equivalent to `z^3 - 3iz - 1 = 0`. -/
lemma putnam_1987_a1_aux2 (x y : ℝ) :
    ((x : ℂ) + y * I) ^ 2 - ((x : ℂ) + y * I)⁻¹ = 3 * I ↔
      ((x : ℂ) + y * I) ^ 3 - 3 * I * ((x : ℂ) + y * I) - 1 = 0 := by
  set z : ℂ := (x : ℂ) + y * I with hz
  constructor
  · intro h
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0] at h
      have h1 : (3 : ℂ) * I = 0 := by simpa using h.symm
      have := congrArg im h1
      norm_num at this
    have step : z * (z ^ 2 - z⁻¹ - 3 * I) = z ^ 3 - 3 * I * z - 1 := by
      rw [mul_sub, mul_sub, mul_inv_cancel₀ hz0]
      ring
    have hzero : z * (z ^ 2 - z⁻¹ - 3 * I) = 0 := by
      rw [sub_eq_zero.mpr h, mul_zero]
    rw [step] at hzero
    exact hzero
  · intro h
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0] at h
      norm_num at h
    have h3 : z * (z ^ 2 - 3 * I) = 1 := by
      have e : z * (z ^ 2 - 3 * I) = z ^ 3 - 3 * I * z := by ring
      rw [e]; exact sub_eq_zero.mp h
    have hinv : z⁻¹ = z ^ 2 - 3 * I := inv_eq_of_mul_eq_one_right h3
    rw [hinv]
    ring

/-- Membership in `C ∩ D` is the complex equation `z^3 - 3iz - 1 = 0`. -/
lemma putnam_1987_a1_aux3 (x y : ℝ) :
    (x ^ 3 - 3 * x * y ^ 2 + 3 * y = 1 ∧ 3 * x ^ 2 * y - 3 * x - y ^ 3 = 0) ↔
      ((x : ℂ) + y * I) ^ 3 - 3 * I * ((x : ℂ) + y * I) - 1 = 0 := by
  set z : ℂ := (x : ℂ) + y * I with hz
  have hzre : z.re = x := by simp [hz]
  have hzim : z.im = y := by simp [hz]
  have h3Ire : (3 * I : ℂ).re = 0 := by simp
  have h3Iim : (3 * I : ℂ).im = 3 := by simp
  have hz2re : (z ^ 2).re = x ^ 2 - y ^ 2 := by
    rw [pow_two, mul_re, hzre, hzim]; ring
  have hz2im : (z ^ 2).im = 2 * x * y := by
    rw [pow_two, mul_im, hzre, hzim]; ring
  have hz3 : z ^ 3 = z ^ 2 * z := by ring
  have hz3re : (z ^ 3).re = x ^ 3 - 3 * x * y ^ 2 := by
    rw [hz3, mul_re, hz2re, hz2im, hzre, hzim]; ring
  have hz3im : (z ^ 3).im = 3 * x ^ 2 * y - y ^ 3 := by
    rw [hz3, mul_im, hz2re, hz2im, hzre, hzim]; ring
  have hre : (z ^ 3 - 3 * I * z).re = x ^ 3 - 3 * x * y ^ 2 + 3 * y := by
    rw [sub_re, mul_re, hz3re, h3Ire, h3Iim, hzre, hzim]; ring
  have him : (z ^ 3 - 3 * I * z).im = 3 * x ^ 2 * y - 3 * x - y ^ 3 := by
    rw [sub_im, mul_im, hz3im, h3Ire, h3Iim, hzre, hzim]; ring
  constructor
  · rintro ⟨hC, hD⟩
    have hw : z ^ 3 - 3 * I * z = 1 := by
      rw [Complex.ext_iff]
      exact ⟨by rw [hre, hC]; simp, by rw [him, hD]; simp⟩
    rw [hw]; ring
  · intro h
    have hw : z ^ 3 - 3 * I * z = 1 := sub_eq_zero.mp h
    constructor
    · have := congrArg re hw
      rw [hre] at this; simp at this; linarith
    · have := congrArg im hw
      rw [him] at this; simp at this; linarith

/-- **Putnam 1987 A1.**  For the curves `A`, `B`, `C`, `D` of the problem,
`A ∩ B = C ∩ D`. -/
theorem putnam_1987_a1 : A ∩ B = C ∩ D := by
  ext p
  obtain ⟨x, y⟩ := p
  simp only [A, B, C, D, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact (putnam_1987_a1_aux1 x y).trans
    ((putnam_1987_a1_aux2 x y).trans (putnam_1987_a1_aux3 x y).symm)

end Putnam.Y1987.A1
