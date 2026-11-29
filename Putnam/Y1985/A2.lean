import Putnam.Common

/-!
# Putnam 1985 — A2

Statement:
  \item[A--2]
  Let $T$ be an acute triangle. Inscribe a rectangle $R$ in $T$ with one
  side along a side of $T$. Then inscribe a rectangle $S$ in the triangle
  formed by the side of $R$ opposite the side on the boundary of $T$,
  and the other two sides of $T$, with one side along the side of
  $R$. For any polygon $X$, let $A(X)$ denote the area of $X$. Find the
  maximum value, or show that no maximum exists, of
  $\frac{A(R)+A(S)}{A(T)}$, where $T$ ranges over all triangles and
  $R,S$ over all rectangles as above.

Source: Provided by user

The maximum is $2/3$ and it is attained: take the height of $R$ to be one
third of the altitude of $T$ and the height of $S$ to be half the altitude
of the triangle above $R$.

The formalization uses coordinates: the chosen side of $T$ is the segment
from $(0,0)$ to $(b,0)$ and the apex is $(c,h)$ with $0 < c < b$, $h > 0$.
The rectangles are given by their corners, obtained by intersecting
horizontal lines with the sides; their areas are the usual products of
width and height.
-/

namespace Putnam.Y1985.A2

/-- A triangle whose chosen side is the segment from `(0,0)` to `(b,0)` and
    whose apex is `(c,h)`. The inequalities `0 < c < b` express the part of
    acuteness that is needed here: the foot of the altitude to the chosen
    side lies in its interior. The bound below is proved for this weaker
    hypothesis, and the witnessing triangle is genuinely acute. -/
structure Triangle where
  b : ℝ
  c : ℝ
  h : ℝ
  hb : 0 < b
  hh : 0 < h
  hc0 : 0 < c
  hcb : c < b

namespace Triangle

noncomputable def A (_T : Triangle) : ℝ × ℝ := (0, 0)
noncomputable def B (T : Triangle) : ℝ × ℝ := (T.b, 0)
noncomputable def C (T : Triangle) : ℝ × ℝ := (T.c, T.h)

/-- Area of the triangle: base times altitude over two. -/
noncomputable def area (T : Triangle) : ℝ := T.b * T.h / 2

/-- The x coordinate where the horizontal line at height `y` meets side `AC`. -/
noncomputable def leftX (T : Triangle) (y : ℝ) : ℝ := T.c / T.h * y

/-- The x coordinate where the horizontal line at height `y` meets side `BC`. -/
noncomputable def rightX (T : Triangle) (y : ℝ) : ℝ := T.b + (T.c - T.b) / T.h * y

/-- Width of the cross-section of `T` at height `y` (similar triangles). -/
lemma width_eq (T : Triangle) (y : ℝ) :
    rightX T y - leftX T y = T.b * (T.h - y) / T.h := by
  unfold rightX leftX
  field_simp [T.hh.ne']
  ring

/-- The top left corner of `R` lies on the side `AC`. -/
lemma leftTop_mem_segment (T : Triangle) {y : ℝ} (hy0 : 0 ≤ y) (hyh : y ≤ T.h) :
    (leftX T y, y) ∈ segment ℝ T.A T.C := by
  refine ⟨1 - y / T.h, y / T.h, ?_, ?_, by ring, ?_⟩
  · have hyh' : y / T.h ≤ 1 := (div_le_one T.hh).2 hyh
    linarith
  · exact div_nonneg hy0 T.hh.le
  · apply Prod.ext
    · simp [Triangle.A, Triangle.C, leftX]
      field_simp [T.hh.ne']
    · simp [Triangle.A, Triangle.C]
      field_simp [T.hh.ne']

/-- The top right corner of `R` lies on the side `BC`. -/
lemma rightTop_mem_segment (T : Triangle) {y : ℝ} (hy0 : 0 ≤ y) (hyh : y ≤ T.h) :
    (rightX T y, y) ∈ segment ℝ T.B T.C := by
  refine ⟨1 - y / T.h, y / T.h, ?_, ?_, by ring, ?_⟩
  · have hyh' : y / T.h ≤ 1 := (div_le_one T.hh).2 hyh
    linarith
  · exact div_nonneg hy0 T.hh.le
  · apply Prod.ext
    · simp [Triangle.B, Triangle.C, rightX]
      field_simp [T.hh.ne']
      ring
    · simp [Triangle.B, Triangle.C]
      field_simp [T.hh.ne']

/-- Area of an axis-aligned rectangle with corners `(x₀,y₀)`, `(x₁,y₀)`,
    `(x₀,y₁)`, `(x₁,y₁)`. -/
noncomputable def rectArea (x0 x1 y0 y1 : ℝ) : ℝ := (x1 - x0) * (y1 - y0)

/-- Area of `R`, the rectangle with base on `AB` and height `y`. -/
noncomputable def areaR (T : Triangle) (y : ℝ) : ℝ :=
  rectArea (leftX T y) (rightX T y) 0 y

lemma areaR_eq (T : Triangle) (y : ℝ) : areaR T y = T.b * y * (T.h - y) / T.h := by
  unfold areaR rectArea
  rw [width_eq]
  ring

/-- The x coordinates of the top side of `S`, obtained by moving the fraction
    `v` of the way from the top side of `R` towards the apex. -/
noncomputable def sLeftX (T : Triangle) (y v : ℝ) : ℝ := (1 - v) * leftX T y + v * T.c
noncomputable def sRightX (T : Triangle) (y v : ℝ) : ℝ := (1 - v) * rightX T y + v * T.c

lemma sWidth_eq (T : Triangle) (y v : ℝ) :
    sRightX T y v - sLeftX T y v = (1 - v) * (T.b * (T.h - y) / T.h) := by
  calc
    sRightX T y v - sLeftX T y v = (1 - v) * (rightX T y - leftX T y) := by
      unfold sRightX sLeftX
      ring
    _ = (1 - v) * (T.b * (T.h - y) / T.h) := by rw [width_eq]

lemma leftX_lt_apexX (T : Triangle) {y : ℝ} (hyh : y < T.h) : leftX T y < T.c := by
  have hdiv : y / T.h < 1 := (div_lt_one T.hh).2 hyh
  have hmul := mul_lt_mul_of_pos_left hdiv T.hc0
  unfold leftX
  rw [show T.c / T.h * y = T.c * (y / T.h) by ring]
  nlinarith

lemma apexX_lt_rightX (T : Triangle) {y : ℝ} (hyh : y < T.h) : T.c < rightX T y := by
  have hdiff : rightX T y - T.c = (T.b - T.c) * (T.h - y) / T.h := by
    unfold rightX
    field_simp [T.hh.ne']
    ring
  have hbc : 0 < T.b - T.c := sub_pos.mpr T.hcb
  have hhy : 0 < T.h - y := by linarith
  have hpos : 0 < (T.b - T.c) * (T.h - y) / T.h := div_pos (mul_pos hbc hhy) T.hh
  nlinarith

/-- The bottom side of `S` lies inside the top side of `R`. -/
lemma sBottom_on_top (T : Triangle) {y v : ℝ} (hyh : y < T.h) (hv0 : 0 < v) (hv1 : v < 1) :
    leftX T y < sLeftX T y v ∧ sLeftX T y v < sRightX T y v ∧ sRightX T y v < rightX T y := by
  have hl : leftX T y < T.c := leftX_lt_apexX T hyh
  have hr : T.c < rightX T y := apexX_lt_rightX T hyh
  have h1v0 : 0 < 1 - v := by linarith
  constructor
  · unfold sLeftX
    nlinarith [mul_lt_mul_of_pos_left hl h1v0, mul_lt_mul_of_pos_left hl hv0]
  constructor
  · have hhy : 0 < T.h - y := by linarith
    have hwpos : 0 < sRightX T y v - sLeftX T y v := by
      rw [sWidth_eq]
      exact mul_pos h1v0 (div_pos (mul_pos T.hb hhy) T.hh)
    linarith
  · unfold sRightX
    nlinarith [mul_lt_mul_of_pos_left hr h1v0, mul_lt_mul_of_pos_left hr hv0]

/-- The top left corner of `S` lies on the side of the upper triangle from
    the top left corner of `R` to the apex. -/
lemma sLeftTop_mem_segment (T : Triangle) {y v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (sLeftX T y v, y + v * (T.h - y)) ∈ segment ℝ (leftX T y, y) T.C := by
  refine ⟨1 - v, v, ?_, hv0, by ring, ?_⟩
  · linarith
  · apply Prod.ext
    · simp [Triangle.C, sLeftX]
    · simp [Triangle.C]
      ring

/-- The top right corner of `S` lies on the side of the upper triangle from
    the top right corner of `R` to the apex. -/
lemma sRightTop_mem_segment (T : Triangle) {y v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (sRightX T y v, y + v * (T.h - y)) ∈ segment ℝ (rightX T y, y) T.C := by
  refine ⟨1 - v, v, ?_, hv0, by ring, ?_⟩
  · linarith
  · apply Prod.ext
    · simp [Triangle.C, sRightX]
    · simp [Triangle.C]
      ring

/-- Area of `S`, the rectangle with base on the top side of `R`. -/
noncomputable def areaS (T : Triangle) (y v : ℝ) : ℝ :=
  rectArea (sLeftX T y v) (sRightX T y v) y (y + v * (T.h - y))

lemma areaS_eq (T : Triangle) (y v : ℝ) :
    areaS T y v = T.b * (T.h - y)^2 * v * (1 - v) / T.h := by
  unfold areaS rectArea
  rw [sWidth_eq]
  ring

/-- The universal upper bound for the ratio. -/
lemma ratio_le (T : Triangle) (y v : ℝ) (hyh : y < T.h) :
    (areaR T y + areaS T y v) / Triangle.area T ≤ (2 : ℝ) / 3 := by
  rw [areaR_eq, areaS_eq, Triangle.area]
  have hbne : T.b ≠ 0 := ne_of_gt T.hb
  have hhne : T.h ≠ 0 := ne_of_gt T.hh
  field_simp [hbne, hhne]
  rw [div_le_iff₀ (sq_pos_of_pos T.hh)]
  set w : ℝ := T.h - y with hw
  have hwpos : 0 < w := by linarith
  have hv : v * (1 - v) ≤ (1 : ℝ) / 4 := by
    nlinarith [sq_nonneg (2 * v - 1)]
  have hvw' := mul_le_mul_of_nonneg_left hv (sq_nonneg w)
  have hvw : w^2 * v * (1 - v) ≤ w^2 / 4 := by nlinarith [hvw']
  nlinarith [hvw, sq_nonneg (2 * T.h - 3 * w)]

end Triangle

open Triangle

/-- The maximum value of `(A(R) + A(S)) / A(T)` is `2/3`, and it is attained. -/
theorem putnam_1985_a2 :
    (∀ (T : Triangle) (y v : ℝ), 0 < y → y < T.h → 0 < v → v < 1 →
      (areaR T y + areaS T y v) / Triangle.area T ≤ (2 : ℝ) / 3) ∧
    (∃ (T : Triangle) (y v : ℝ), 0 < y ∧ y < T.h ∧ 0 < v ∧ v < 1 ∧
      (areaR T y + areaS T y v) / Triangle.area T = (2 : ℝ) / 3) := by
  constructor
  · intro T y v _ hyh _ _
    exact Triangle.ratio_le T y v hyh
  · refine ⟨⟨1, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      1 / 3, 1 / 2, ?_⟩
    norm_num [Triangle.area, areaR_eq, areaS_eq]

end Putnam.Y1985.A2
