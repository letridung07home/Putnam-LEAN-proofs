import Putnam.Common

/-!
# Putnam 1985 — B4

Statement:
  \item[B--4]
  Let $C$ be the unit circle $x^2+y^2=1$. A point $p$ is chosen randomly
  on the circumference $C$ and another point $q$ is chosen randomly from
  the interior of $C$ (these points are chosen independently and
  uniformly over their domains). Let $R$ be the rectangle with sides
  parallel to the $x$ and $y$-axes with diagonal $pq$. What is the
  probability that no point of $R$ lies outside of $C$?

Answer: $4/\pi^2$.

For fixed $p=(a,b)$ on the circle, the four corners of $R$ include
$(a,q_y)$ and $(q_x,b)$, so $R \subseteq C$ forces $|q_x| \le |a|$ and
$|q_y| \le |b|$; conversely those two inequalities put $R$ inside the
inscribed rectangle $[-|a|,|a|]\times[-|b|,|b|]$. Hence the conditional
probability in $q$ is $4|ab|/\pi$. Writing $p=(\cos\theta,\sin\theta)$ with
$\theta$ uniform on $[0,2\pi]$ gives
$$
  \frac{1}{2\pi}\int_0^{2\pi}\frac{4|\cos\theta\sin\theta|}{\pi}\,d\theta
  =\frac{4}{\pi^2},
$$
using $\int_0^{2\pi}|\cos\theta\sin\theta|\,d\theta=2$.

Formalization: `p` is parametrized by its angle $\theta$ with uniform density
$1/(2\pi)$; `condProb θ` is the area of the allowed $q$-region divided by the
area $\pi$ of the unit disk (the allowed region is always an inscribed
rectangle, hence lies inside the disk). The overall probability is the
average of `condProb` over $\theta \in [0,2\pi]$.
-/

namespace Putnam.Y1985.B4

open MeasureTheory

/-- The rectangle (including boundary) with sides parallel to the axes and
    diagonal `p q` lies in the closed unit disk. -/
def rectInside (p q : ℝ × ℝ) : Prop :=
  ∀ x y : ℝ, min p.1 q.1 ≤ x → x ≤ max p.1 q.1 →
    min p.2 q.2 ≤ y → y ≤ max p.2 q.2 → x ^ 2 + y ^ 2 ≤ 1

lemma rectInside_iff {p q : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1) :
    rectInside p q ↔ |q.1| ≤ |p.1| ∧ |q.2| ≤ |p.2| := by
  constructor
  · intro h
    constructor
    · have hcorner : q.1 ^ 2 + p.2 ^ 2 ≤ 1 :=
        h q.1 p.2 (min_le_right _ _) (le_max_right _ _) (min_le_left _ _) (le_max_left _ _)
      have hsq : q.1 ^ 2 ≤ p.1 ^ 2 := by nlinarith
      exact sq_le_sq.mp hsq
    · have hcorner : p.1 ^ 2 + q.2 ^ 2 ≤ 1 :=
        h p.1 q.2 (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
      have hsq : q.2 ^ 2 ≤ p.2 ^ 2 := by nlinarith
      exact sq_le_sq.mp hsq
  · rintro ⟨hq1, hq2⟩ x y hxmin hxmax hymin hymax
    have hxabs : |x| ≤ |p.1| := by
      rw [abs_le] at hq1 ⊢
      constructor
      · have hlow : -(abs p.1) ≤ min p.1 q.1 :=
          le_min (neg_abs_le p.1) hq1.1
        exact le_trans hlow hxmin
      · have hhigh : max p.1 q.1 ≤ |p.1| :=
          max_le (le_abs_self p.1) hq1.2
        exact le_trans hxmax hhigh
    have hyabs : |y| ≤ |p.2| := by
      rw [abs_le] at hq2 ⊢
      constructor
      · have hlow : -(abs p.2) ≤ min p.2 q.2 :=
          le_min (neg_abs_le p.2) hq2.1
        exact le_trans hlow hymin
      · have hhigh : max p.2 q.2 ≤ |p.2| :=
          max_le (le_abs_self p.2) hq2.2
        exact le_trans hymax hhigh
    have hxsq : x ^ 2 ≤ p.1 ^ 2 := sq_le_sq.mpr hxabs
    have hysq : y ^ 2 ≤ p.2 ^ 2 := sq_le_sq.mpr hyabs
    nlinarith

lemma circle_cos_sin (θ : ℝ) : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := by
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- For `p = (cos θ, sin θ)`, the allowed `q` form the inscribed rectangle
    `[-|cos θ|, |cos θ|] × [-|sin θ|, |sin θ|]`. -/
lemma allowed_eq_rect (θ : ℝ) :
    {q : ℝ × ℝ | rectInside (Real.cos θ, Real.sin θ) q} =
      Set.Icc (-|Real.cos θ|) |Real.cos θ| ×ˢ Set.Icc (-|Real.sin θ|) |Real.sin θ| := by
  ext q
  change rectInside (Real.cos θ, Real.sin θ) q ↔
    q.1 ∈ Set.Icc (-|Real.cos θ|) |Real.cos θ| ∧
      q.2 ∈ Set.Icc (-|Real.sin θ|) |Real.sin θ|
  rw [rectInside_iff (circle_cos_sin θ)]
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(abs_le.mp h1).1, (abs_le.mp h1).2⟩,
      ⟨(abs_le.mp h2).1, (abs_le.mp h2).2⟩⟩
  · rintro ⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩
    exact ⟨abs_le.mpr ⟨h1lo, h1hi⟩, abs_le.mpr ⟨h2lo, h2hi⟩⟩

lemma volume_rect (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (volume (Set.Icc (-a) a ×ˢ Set.Icc (-b) b)).toReal = 4 * a * b := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  rw [MeasureTheory.Measure.prod_prod]
  rw [Real.volume_Icc, Real.volume_Icc]
  have h1 : 0 ≤ a - -a := by linarith
  have h2 : 0 ≤ b - -b := by linarith
  rw [ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]
  ring

/-- Conditional probability that `R ⊆ C` given the angle `θ` of `p`: the area
    of the allowed region divided by the area `π` of the unit disk. -/
noncomputable def condProb (θ : ℝ) : ℝ :=
  (volume {q : ℝ × ℝ | rectInside (Real.cos θ, Real.sin θ) q}).toReal / Real.pi

lemma condProb_eq (θ : ℝ) : condProb θ = 4 * |Real.cos θ * Real.sin θ| / Real.pi := by
  rw [condProb, allowed_eq_rect]
  rw [volume_rect _ _ (abs_nonneg _) (abs_nonneg _)]
  rw [abs_mul]
  ring

lemma integral_abs_sin_0_pi : ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| = 2 := by
  calc
    ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| = ∫ x in (0 : ℝ)..Real.pi, Real.sin x := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) Real.pi := by
        simpa [Set.uIcc, Real.pi_pos.le] using hx
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2)
    _ = 2 := by
      rw [integral_sin]
      norm_num [Real.cos_pi]

lemma integral_abs_sin_interval (k : ℕ) :
    ∫ x in (k : ℝ) * Real.pi..((k + 1 : ℕ) : ℝ) * Real.pi, |Real.sin x| = 2 := by
  have hshift := intervalIntegral.integral_comp_add_right (fun x : ℝ => |Real.sin x|)
    ((k : ℝ) * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
  have hstart : (0 : ℝ) + (k : ℝ) * Real.pi = (k : ℝ) * Real.pi := by ring
  have hend : Real.pi + (k : ℝ) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by
    norm_num
    ring
  rw [hstart, hend] at hshift
  rw [← hshift]
  calc
    ∫ x in (0 : ℝ)..Real.pi, |Real.sin (x + (k : ℝ) * Real.pi)| =
        ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| := by
      apply intervalIntegral.integral_congr
      intro x hx
      change |Real.sin (x + (k : ℝ) * Real.pi)| = |Real.sin x|
      rw [Real.sin_add_nat_mul_pi]
      simp [abs_mul]
    _ = 2 := integral_abs_sin_0_pi

lemma integral_abs_sin_0_four_pi : ∫ x in (0 : ℝ)..4 * Real.pi, |Real.sin x| = 8 := by
  let f : ℝ → ℝ := fun x => |Real.sin x|
  have h01 : IntervalIntegrable f volume (0 : ℝ) Real.pi :=
    (continuous_abs.comp Real.continuous_sin).intervalIntegrable _ _
  have h12 : IntervalIntegrable f volume Real.pi (2 * Real.pi) :=
    (continuous_abs.comp Real.continuous_sin).intervalIntegrable _ _
  have h23 : IntervalIntegrable f volume (2 * Real.pi) (3 * Real.pi) :=
    (continuous_abs.comp Real.continuous_sin).intervalIntegrable _ _
  have h34 : IntervalIntegrable f volume (3 * Real.pi) (4 * Real.pi) :=
    (continuous_abs.comp Real.continuous_sin).intervalIntegrable _ _
  have h02 : IntervalIntegrable f volume (0 : ℝ) (2 * Real.pi) :=
    (continuous_abs.comp Real.continuous_sin).intervalIntegrable _ _
  have h03 : IntervalIntegrable f volume (0 : ℝ) (3 * Real.pi) :=
    (continuous_abs.comp Real.continuous_sin).intervalIntegrable _ _
  have hA : (∫ x in (0 : ℝ)..Real.pi, f x) + (∫ x in Real.pi..2 * Real.pi, f x) =
      ∫ x in (0 : ℝ)..2 * Real.pi, f x :=
    intervalIntegral.integral_add_adjacent_intervals h01 h12
  have hB : (∫ x in (0 : ℝ)..2 * Real.pi, f x) + (∫ x in 2 * Real.pi..3 * Real.pi, f x) =
      ∫ x in (0 : ℝ)..3 * Real.pi, f x :=
    intervalIntegral.integral_add_adjacent_intervals h02 h23
  have hC : (∫ x in (0 : ℝ)..3 * Real.pi, f x) + (∫ x in 3 * Real.pi..4 * Real.pi, f x) =
      ∫ x in (0 : ℝ)..4 * Real.pi, f x :=
    intervalIntegral.integral_add_adjacent_intervals h03 h34
  have h0 : ∫ x in (0 : ℝ)..Real.pi, f x = 2 := by
    simpa [f] using integral_abs_sin_0_pi
  have h1 : ∫ x in Real.pi..2 * Real.pi, f x = 2 := by
    simpa [f] using integral_abs_sin_interval 1
  have h2 : ∫ x in 2 * Real.pi..3 * Real.pi, f x = 2 := by
    simpa [f] using integral_abs_sin_interval 2
  have h3 : ∫ x in 3 * Real.pi..4 * Real.pi, f x = 2 := by
    simpa [f] using integral_abs_sin_interval 3
  change ∫ x in (0 : ℝ)..4 * Real.pi, f x = 8
  rw [← hC, ← hB, ← hA, h0, h1, h2, h3]
  norm_num

lemma integral_abs_cos_sin : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ * Real.sin θ| = 2 := by
  calc
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ * Real.sin θ| =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.sin (2 * θ)| / 2 := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      change |Real.cos θ * Real.sin θ| = |Real.sin (2 * θ)| / 2
      rw [Real.sin_two_mul, abs_mul, abs_mul, abs_mul]
      norm_num
      ring
    _ = (2 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..(4 * Real.pi), |Real.sin x| / 2 := by
      rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => |Real.sin x| / 2)
        (by norm_num : (2 : ℝ) ≠ 0)]
      have hb1 : (2 : ℝ) * 0 = 0 := by ring
      have hb2 : (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi := by ring
      rw [hb1, hb2]
      rfl
    _ = 2 := by
      have hdiv : (fun x : ℝ => |Real.sin x| / 2) = fun x => |Real.sin x| * (1 / 2 : ℝ) := by
        funext x
        ring
      rw [hdiv, intervalIntegral.integral_mul_const, integral_abs_sin_0_four_pi]
      ring

/-- The probability that the rectangle lies in the disk: average the
    conditional probability over the uniformly distributed angle of `p`. -/
noncomputable def probability : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), condProb θ

theorem putnam_1985_b4 : probability = 4 / Real.pi ^ 2 := by
  have hInt : ∫ θ in (0 : ℝ)..(2 * Real.pi), condProb θ = 8 / Real.pi := by
    calc
      ∫ θ in (0 : ℝ)..(2 * Real.pi), condProb θ =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), 4 * |Real.cos θ * Real.sin θ| / Real.pi := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact condProb_eq θ
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (4 / Real.pi) * |Real.cos θ * Real.sin θ| := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        ring
      _ = (4 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ * Real.sin θ| := by
        rw [intervalIntegral.integral_const_mul]
      _ = 8 / Real.pi := by
        rw [integral_abs_cos_sin]
        ring
  rw [probability, hInt]
  field_simp [Real.pi_ne_zero]
  ring

end Putnam.Y1985.B4
