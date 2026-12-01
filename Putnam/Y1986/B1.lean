import Putnam.Common

/-!
# Putnam 1986 — B1

Statement:
  \item[B--1]
  Inscribe a rectangle of base $b$ and height $h$ in a circle of radius
  one, and inscribe an isosceles triangle in the region of the circle
  cut off by one base of the rectangle (with that side as the base of
  the triangle).
  For what
  value of $h$ do the rectangle and triangle have the same area?

The answer is $h = 2/5$.

Normalise coordinates so the unit circle is $\{(x,y): x^2+y^2=1\}$, the
rectangle is centred at the origin with vertices $(\pm b/2,\pm h/2)$, and the
chosen base is the top side joining $(-b/2,h/2)$ to $(b/2,h/2)$ (the bottom
side is symmetric). "Inscribed" means $(b/2)^2+(h/2)^2=1$, i.e. the diagonal
$b$–$h$ rectangle has length $2$, the diameter.

The apex $P=(x,y)$ of the inscribed isosceles triangle lies on the circle
inside the cap $y\ge h/2$, and is equidistant from the base's endpoints;
algebraically this forces $x=0$ and then $y=1$. So the triangle has base $b$
and height $1-h/2$, hence area $\tfrac12 b(1-h/2)$. Equality of areas,
$bh=\tfrac12 b(1-h/2)$ with $b>0$, gives $5h=2$, i.e. $h=2/5$.

The main theorem records this uniqueness; `putnam_1986_b1_aux4` shows the
value is attained (take $b=\sqrt{96/25}$).
-/

namespace Putnam.Y1986.B1

/-- Squared distance between two points of the plane (as pairs of reals). -/
def distSq (P Q : ℝ × ℝ) : ℝ := (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- A rectangle with base `b` and height `h` inscribed in the unit circle has
    diagonal equal to the diameter: `(b/2)^2 + (h/2)^2 = 1` iff `b^2+h^2=4`. -/
lemma putnam_1986_b1_aux1 (b h : ℝ) (hcirc : (b / 2) ^ 2 + (h / 2) ^ 2 = 1) :
    b ^ 2 + h ^ 2 = 4 := by
  nlinarith

/-- The apex of an isosceles triangle whose base is the chord from
    `(-b/2,h/2)` to `(b/2,h/2)` lies on its perpendicular bisector `x=0`.
    (The equality of squared distances has already been simplified by `simp`.) -/
lemma putnam_1986_b1_aux2 (b x : ℝ) (hb : b ≠ 0)
    (hiso : (x - (-b / 2)) ^ 2 = (x - b / 2) ^ 2) : x = 0 := by
  have hbx : b * x = 0 := by nlinarith
  exact (mul_eq_zero.mp hbx).resolve_left hb

/-- The only point of the unit circle with `x=0` that lies in the cap
    `y ≥ h/2 > 0` is the top of the circle `(0,1)`. -/
lemma putnam_1986_b1_aux3 (h x y : ℝ) (hh : 0 < h)
    (hcirc : x ^ 2 + y ^ 2 = 1) (hx : x = 0) (hcap : h / 2 ≤ y) : y = 1 := by
  subst x
  have hy2 : y ^ 2 = 1 := by nlinarith
  have hypos : 0 < y := by nlinarith
  nlinarith

/-- If a rectangle of base `b > 0` and height `h > 0` is inscribed in the unit
    circle, and the isosceles triangle inscribed in the cap cut off by its top
    base has the same area as the rectangle, then `h = 2/5`.

    Here `P` is the triangle's apex: it is on the circle (`hPcirc`), inside the
    cap (`hPcap`), and equidistant from the two endpoints of the base (`hPiso`);
    the triangle's area is `½ * b * (P.2 - h/2)` (`heq`). -/
theorem putnam_1986_b1 (b h : ℝ) (hb : 0 < b) (hh : 0 < h)
    (hcirc : (b / 2) ^ 2 + (h / 2) ^ 2 = 1)
    (P : ℝ × ℝ)
    (hPcirc : P.1 ^ 2 + P.2 ^ 2 = 1)
    (hPcap : h / 2 ≤ P.2)
    (hPiso : distSq P ((-b / 2, h / 2) : ℝ × ℝ) =
      distSq P ((b / 2, h / 2) : ℝ × ℝ))
    (heq : b * h = (1 / 2) * b * (P.2 - h / 2)) :
    h = 2 / 5 := by
  rcases P with ⟨x, y⟩
  simp [distSq] at hPiso
  have hx : x = 0 := putnam_1986_b1_aux2 b x (ne_of_gt hb) hPiso
  have hy : y = 1 := putnam_1986_b1_aux3 h x y hh hPcirc hx hPcap
  have hdiag : b ^ 2 + h ^ 2 = 4 := putnam_1986_b1_aux1 b h hcirc
  rw [hy] at heq
  nlinarith [hb, hh, hdiag]

/-- The value `h = 2/5` is really attained: with `b = sqrt(96/25) > 0` the
    rectangle is inscribed in the unit circle and its area `b·(2/5)` equals
    the triangle area `½·b·(1 - (2/5)/2)`. -/
lemma putnam_1986_b1_aux4 :
    ∃ b : ℝ, 0 < b ∧ (b / 2) ^ 2 + ((2 / 5 : ℝ) / 2) ^ 2 = 1 ∧
      b * (2 / 5 : ℝ) = (1 / 2) * b * (1 - (2 / 5 : ℝ) / 2) := by
  refine ⟨Real.sqrt (96 / 25), ?_, ?_, ?_⟩
  · exact Real.sqrt_pos.2 (by norm_num)
  · have hb2 : (Real.sqrt (96 / 25)) ^ 2 = (96 / 25 : ℝ) := by
      rw [Real.sq_sqrt]
      norm_num
    nlinarith
  · ring

end Putnam.Y1986.B1
