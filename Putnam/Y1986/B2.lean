import Putnam.Common

/-!
# Putnam 1986 — B2

Statement:
  \item[B--2]
  Prove that there are only a finite number of possibilities for the
  ordered triple $T=(x-y,y-z,z-x)$, where $x,y,z$ are complex numbers
  satisfying the simultaneous equations
  \[
  x(x-1)+2yz = y(y-1)+2zx = z(z-1)+2xy,
  \]
  and list all such triples $T$.

The answer is
$T \in \{(0,0,0),(0,-1,1),(1,0,-1),(-1,1,0)\}$, and each of these four
triples occurs.

Subtracting consecutive equalities gives
$$(x-y)(x+y-2z-1)=0,\quad (y-z)(y+z-2x-1)=0,\quad (z-x)(z+x-2y-1)=0.$$
Writing $a=x-y$, $b=y-z$, $c=z-x$ (so $a+b+c=0$) these become
$a(b-c-1)=0$, $b(c-a-1)=0$, $c(a-b-1)=0$. If all of $a,b,c$ are nonzero
then $b-c=c-a=a-b=1$, whose sum says $0=3$, impossible. If two of them
vanish, so does the third. If exactly one vanishes, say $a=0$, the other
two equations force $b=-1$ and $c=1$; cyclically this gives the three
nonzero triples.
-/

namespace Putnam.Y1986.B2

/-- The four candidate values of the ordered triple `(x-y, y-z, z-x)`. -/
def poss : Set (ℂ × ℂ × ℂ) :=
  {((0 : ℂ), (0 : ℂ), (0 : ℂ)),
   ((0 : ℂ), (-1 : ℂ), (1 : ℂ)),
   ((1 : ℂ), (0 : ℂ), (-1 : ℂ)),
   ((-1 : ℂ), (1 : ℂ), (0 : ℂ))}

/-- The set of all triples arising from a solution of the equations. -/
def realizable : Set (ℂ × ℂ × ℂ) :=
  {T | ∃ x y z : ℂ,
    x * (x - 1) + 2 * y * z = y * (y - 1) + 2 * z * x ∧
    y * (y - 1) + 2 * z * x = z * (z - 1) + 2 * x * y ∧
    T = (x - y, y - z, z - x)}

/-- Classification of triples `a,b,c` with `a+b+c=0` and
    `a*(b-c-1) = b*(c-a-1) = c*(a-b-1) = 0`. -/
lemma putnam_1986_b2_aux1 (a b c : ℂ) (hsum : a + b + c = 0)
    (h1 : a * (b - c - 1) = 0) (h2 : b * (c - a - 1) = 0)
    (h3 : c * (a - b - 1) = 0) :
    (a, b, c) = ((0 : ℂ), 0, 0) ∨
    (a, b, c) = (0, -1, 1) ∨
    (a, b, c) = (1, 0, -1) ∨
    (a, b, c) = (-1, 1, 0) := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c = 0 := by
        rw [ha, hb] at hsum
        simpa using hsum
      left
      simp [ha, hb, hc]
    · by_cases hc : c = 0
      · exfalso
        rw [ha, hc] at hsum
        have hb0 : b = 0 := by simpa using hsum
        exact hb hb0
      · have hca : c - a - 1 = 0 := (mul_eq_zero.mp h2).resolve_left hb
        have hab : a - b - 1 = 0 := (mul_eq_zero.mp h3).resolve_left hc
        have hc1 : c = 1 := by linear_combination hca + ha
        have hbm1 : b = -1 := by linear_combination -hab + ha
        right; left
        simp [ha, hbm1, hc1]
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · exfalso
        rw [hb, hc] at hsum
        have ha0 : a = 0 := by simpa using hsum
        exact ha ha0
      · have hbc : b - c - 1 = 0 := (mul_eq_zero.mp h1).resolve_left ha
        have hab : a - b - 1 = 0 := (mul_eq_zero.mp h3).resolve_left hc
        have hcm1 : c = -1 := by linear_combination -hbc + hb
        have ha1 : a = 1 := by linear_combination hab + hb
        right; right; left
        simp [ha1, hb, hcm1]
    · by_cases hc : c = 0
      · have hbc : b - c - 1 = 0 := (mul_eq_zero.mp h1).resolve_left ha
        have hca : c - a - 1 = 0 := (mul_eq_zero.mp h2).resolve_left hb
        have hb1 : b = 1 := by linear_combination hbc + hc
        have ham1 : a = -1 := by linear_combination -hca + hc
        right; right; right
        simp [ham1, hb1, hc]
      · have hbc : b - c - 1 = 0 := (mul_eq_zero.mp h1).resolve_left ha
        have hca : c - a - 1 = 0 := (mul_eq_zero.mp h2).resolve_left hb
        have hab : a - b - 1 = 0 := (mul_eq_zero.mp h3).resolve_left hc
        exfalso
        have h03 : (3 : ℂ) = 0 := by linear_combination -hbc - hca - hab
        norm_num at h03

/-- Any solution of the simultaneous equations yields one of the four triples. -/
lemma putnam_1986_b2_aux2 (x y z : ℂ)
    (hxy : x * (x - 1) + 2 * y * z = y * (y - 1) + 2 * z * x)
    (hyz : y * (y - 1) + 2 * z * x = z * (z - 1) + 2 * x * y) :
    (x - y, y - z, z - x) ∈ poss := by
  let a : ℂ := x - y
  let b : ℂ := y - z
  let c : ℂ := z - x
  have hsum : a + b + c = 0 := by
    simp [a, b, c]
  have hxy_sub : (x - y) * (x + y - 2 * z - 1) = 0 := by
    calc
      (x - y) * (x + y - 2 * z - 1) =
          (x * (x - 1) + 2 * y * z) - (y * (y - 1) + 2 * z * x) := by ring
      _ = 0 := sub_eq_zero.mpr hxy
  have hyz_sub : (y - z) * (y + z - 2 * x - 1) = 0 := by
    calc
      (y - z) * (y + z - 2 * x - 1) =
          (y * (y - 1) + 2 * z * x) - (z * (z - 1) + 2 * x * y) := by ring
      _ = 0 := sub_eq_zero.mpr hyz
  have hzx_sub : (z - x) * (z + x - 2 * y - 1) = 0 := by
    calc
      (z - x) * (z + x - 2 * y - 1) =
          (z * (z - 1) + 2 * x * y) - (x * (x - 1) + 2 * y * z) := by ring
      _ = 0 := sub_eq_zero.mpr (hxy.trans hyz).symm
  have h1 : a * (b - c - 1) = 0 := by
    dsimp [a, b, c]
    calc
      (x - y) * ((y - z) - (z - x) - 1) =
          (x - y) * (x + y - 2 * z - 1) := by ring
      _ = 0 := hxy_sub
  have h2 : b * (c - a - 1) = 0 := by
    dsimp [a, b, c]
    calc
      (y - z) * ((z - x) - (x - y) - 1) =
          (y - z) * (y + z - 2 * x - 1) := by ring
      _ = 0 := hyz_sub
  have h3 : c * (a - b - 1) = 0 := by
    dsimp [a, b, c]
    calc
      (z - x) * ((x - y) - (y - z) - 1) =
          (z - x) * (z + x - 2 * y - 1) := by ring
      _ = 0 := hzx_sub
  change (a, b, c) ∈ poss
  rcases putnam_1986_b2_aux1 a b c hsum h1 h2 h3 with h | h | h | h
  · rw [h]; simp [poss]
  · rw [h]; simp [poss]
  · rw [h]; simp [poss]
  · rw [h]; simp [poss]

/-- The set of realizable triples is exactly the four-element set `poss`:
    there are only finitely many possibilities, and they are
    $(0,0,0)$, $(0,-1,1)$, $(1,0,-1)$, $(-1,1,0)$. -/
theorem putnam_1986_b2 : realizable = poss := by
  ext T
  constructor
  · rintro ⟨x, y, z, hxy, hyz, rfl⟩
    exact putnam_1986_b2_aux2 x y z hxy hyz
  · intro hT
    simp [poss] at hT
    rcases hT with h | h | h | h
    · rw [h]
      exact ⟨0, 0, 0, by ring, by ring, by norm_num⟩
    · rw [h]
      exact ⟨0, 0, 1, by ring, by ring, by norm_num⟩
    · rw [h]
      exact ⟨1, 0, 0, by ring, by ring, by norm_num⟩
    · rw [h]
      exact ⟨0, 1, 0, by ring, by ring, by norm_num⟩

/-- Finiteness of the set of possibilities, stated explicitly. -/
lemma putnam_1986_b2_finite : realizable.Finite := by
  rw [putnam_1986_b2]
  simp [poss]

end Putnam.Y1986.B2
