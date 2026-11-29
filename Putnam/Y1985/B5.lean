import Putnam.Common

set_option maxHeartbeats 10000000

/-!
# Putnam 1985 — B5

Statement:
  \item[B--5]
  Evaluate $\int_0^\infty t^{-1/2}e^{-1985(t+t^{-1})}\,dt$. You may
  assume that $\int_{-\infty}^\infty e^{-x^2}\,dx = \sqrt{\pi}$.

Answer: $\sqrt{\pi/1985}\,e^{-3970}$.

With $a=1985$, substitute $t=u^2$ to get
$2\int_0^\infty e^{-a(u^2+u^{-2})}\,du = 2e^{-2a}\int_0^\infty e^{-a(u-u^{-1})^2}\,du$.
The involution $u\mapsto 1/u$ shows $\int_0^\infty e^{-a(u-u^{-1})^2}\,du =
\int_0^\infty u^{-2}e^{-a(u-u^{-1})^2}\,du$, while $x=u-1/u$ maps $(0,\infty)$
bijectively onto $\mathbb{R}$ with $dx=(1+u^{-2})\,du$. Hence
$2\int_0^\infty e^{-a(u-u^{-1})^2}\,du = \int_{-\infty}^\infty e^{-ax^2}\,dx
= \sqrt{\pi/a}$, and the answer follows.

Formalization: the integrals are Lebesgue integrals over `Set.Ioi 0` and over
`ℝ`; the substitution formula used is
`integral_image_eq_integral_abs_deriv_smul` (no integrability hypotheses),
and the Gaussian value is `integral_gaussian a`.
-/


open MeasureTheory Set

namespace Putnam.Y1985.B5

noncomputable section

/-- The integrand `t^{-1/2} e^{-a(t+t^{-1})}` (rpow at `t ≤ 0` is 0). -/
def integrand (a : ℝ) (t : ℝ) : ℝ := t ^ (-1 / 2 : ℝ) * Real.exp (-a * (t + t⁻¹))

/-- The symmetrized integrand `e^{-a(u-u^{-1})^2}` on `u > 0`. -/
def G (a : ℝ) (u : ℝ) : ℝ := Real.exp (-a * (u - u⁻¹) ^ 2)

lemma image_sq : ((fun u : ℝ => u ^ 2) '' Ioi (0 : ℝ)) = Ioi (0 : ℝ) := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact sq_pos_of_pos (by simpa only [Set.mem_Ioi] using hu)
  · intro ht
    refine ⟨Real.sqrt t, ?_, ?_⟩
    · exact Real.sqrt_pos.2 (by simpa only [Set.mem_Ioi] using ht)
    · exact Real.sq_sqrt (le_of_lt (by simpa only [Set.mem_Ioi] using ht))

lemma image_inv : ((fun u : ℝ => u⁻¹) '' Ioi (0 : ℝ)) = Ioi (0 : ℝ) := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact inv_pos.mpr (by simpa only [Set.mem_Ioi] using hu)
  · intro ht
    refine ⟨t⁻¹, ?_, ?_⟩
    · exact inv_pos.mpr (by simpa only [Set.mem_Ioi] using ht)
    · simp

lemma inv_eq_of_mul_eq_one_right' {x y : ℝ} (h : x * y = 1) : x⁻¹ = y := by
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_mul] at h
    norm_num at h
  apply mul_left_cancel₀ hx
  rw [mul_inv_cancel₀ hx, h]

lemma image_sub_inv : ((fun u : ℝ => u - u⁻¹) '' Ioi (0 : ℝ)) = univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    let s : ℝ := Real.sqrt (x ^ 2 + 4)
    let u : ℝ := (x + s) / 2
    have hs_sq : s ^ 2 = x ^ 2 + 4 := by
      dsimp [s]
      rw [Real.sq_sqrt]
      nlinarith
    have hs_nonneg : 0 ≤ s := by dsimp [s]; positivity
    have hs_gt_abs : |x| < s := by
      have hsq : x ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
      nlinarith [sq_nonneg (s - |x|), abs_nonneg x, sq_abs x]
    have hu_pos : 0 < u := by
      dsimp [u]
      have : -x < s := lt_of_le_of_lt (neg_le_abs x) hs_gt_abs
      linarith
    refine ⟨u, hu_pos, ?_⟩
    have hprod : (x + s) * (s - x) = 4 := by nlinarith [hs_sq]
    have hmul : ((x + s) / 2) * ((s - x) / 2) = 1 := by
      rw [show (x + s) / 2 * ((s - x) / 2) = ((x + s) * (s - x)) / 4 by ring]
      rw [hprod]
      norm_num
    have hinv : u⁻¹ = (s - x) / 2 := by
      dsimp [u]
      exact inv_eq_of_mul_eq_one_right' hmul
    dsimp [u]
    rw [hinv]
    ring

lemma deriv_sq (u : ℝ) : HasDerivWithinAt (fun u : ℝ => u ^ 2) (2 * u) (Ioi 0) u := by
  simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt

lemma deriv_inv (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(u ^ 2)⁻¹) (Ioi 0) u := by
  exact (hasDerivAt_inv (ne_of_gt (by simpa only [Set.mem_Ioi] using hu))).hasDerivWithinAt

lemma deriv_sub_inv (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun u : ℝ => u - u⁻¹) (1 + (u ^ 2)⁻¹) (Ioi 0) u := by
  have h : HasDerivAt (fun u : ℝ => u - u⁻¹) (1 + (u ^ 2)⁻¹) u := by
    convert (hasDerivAt_id u).sub (hasDerivAt_inv (ne_of_gt (by simpa only [Set.mem_Ioi] using hu))) using 1
    · ext x
      rfl
    · ring
  exact h.hasDerivWithinAt

lemma inj_sq : InjOn (fun u : ℝ => u ^ 2) (Ioi 0) := by
  intro u hu v hv huv
  have hu' : 0 < u := by simpa only [Set.mem_Ioi] using hu
  have hv' : 0 < v := by simpa only [Set.mem_Ioi] using hv
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp huv with h | h
  · exact h
  · nlinarith

lemma inj_inv : InjOn (fun u : ℝ => u⁻¹) (Ioi 0) := by
  intro u hu v hv huv
  exact inv_injective huv

lemma inj_sub_inv : InjOn (fun u : ℝ => u - u⁻¹) (Ioi 0) := by
  intro u hu v hv huv
  have hu' : 0 < u := by simpa only [Set.mem_Ioi] using hu
  have hv' : 0 < v := by simpa only [Set.mem_Ioi] using hv
  have huvprod : 0 < u * v := mul_pos hu' hv'
  have huv' : u - v = u⁻¹ - v⁻¹ := by linarith
  have hinvdiff : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by
    field_simp [hu'.ne', hv'.ne']
  have hEq : u - v = (v - u) / (u * v) := huv'.trans hinvdiff
  have hclear : (u - v) * (u * v) = v - u := by
    rw [hEq]
    field_simp [huvprod.ne']
  have hcalc : (u - v) * (u * v + 1) = 0 := by
    nlinarith [hclear]
  have hpos : 0 < u * v + 1 := by positivity
  rcases mul_eq_zero.mp hcalc with hzero | hzero
  · linarith
  · exfalso
    exact (ne_of_gt hpos) hzero

lemma integral_sq_subst (g : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), g t = ∫ u in Ioi (0 : ℝ), (2 * u) * g (u ^ 2) := by
  calc
    ∫ t in Ioi (0 : ℝ), g t = ∫ t in (fun u : ℝ => u ^ 2) '' Ioi (0 : ℝ), g t := by
      rw [image_sq]
    _ = ∫ u in Ioi (0 : ℝ), |2 * u| • g (u ^ 2) :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun u _ => deriv_sq u) inj_sq g
    _ = ∫ u in Ioi (0 : ℝ), (2 * u) * g (u ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu' : 0 < u := by simpa only [Set.mem_Ioi] using hu
      change |2 * u| * g (u ^ 2) = (2 * u) * g (u ^ 2)
      rw [abs_of_pos (mul_pos (by norm_num) hu')]

lemma integral_inv_subst (g : ℝ → ℝ) :
    ∫ u in Ioi (0 : ℝ), g u = ∫ u in Ioi (0 : ℝ), (u ^ 2)⁻¹ * g (u⁻¹) := by
  calc
    ∫ u in Ioi (0 : ℝ), g u = ∫ u in (fun u : ℝ => u⁻¹) '' Ioi (0 : ℝ), g u := by
      rw [image_inv]
    _ = ∫ u in Ioi (0 : ℝ), |-(u ^ 2)⁻¹| • g (u⁻¹) :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun u hu => deriv_inv u hu) inj_inv g
    _ = ∫ u in Ioi (0 : ℝ), (u ^ 2)⁻¹ * g (u⁻¹) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      change |-(u ^ 2)⁻¹| * g (u⁻¹) = (u ^ 2)⁻¹ * g (u⁻¹)
      rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u))]

lemma integral_sub_inv_subst (g : ℝ → ℝ) :
    ∫ x : ℝ, g x = ∫ u in Ioi (0 : ℝ), (1 + (u ^ 2)⁻¹) * g (u - u⁻¹) := by
  calc
    ∫ x : ℝ, g x = ∫ x in (fun u : ℝ => u - u⁻¹) '' Ioi (0 : ℝ), g x := by
      rw [image_sub_inv]
      simp
    _ = ∫ u in Ioi (0 : ℝ), |1 + (u ^ 2)⁻¹| • g (u - u⁻¹) :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun u hu => deriv_sub_inv u hu) inj_sub_inv g
    _ = ∫ u in Ioi (0 : ℝ), (1 + (u ^ 2)⁻¹) * g (u - u⁻¹) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      change |1 + (u ^ 2)⁻¹| * g (u - u⁻¹) = (1 + (u ^ 2)⁻¹) * g (u - u⁻¹)
      rw [abs_of_pos (by positivity : 0 < 1 + (u ^ 2)⁻¹)]

lemma rpow_sq_half (u : ℝ) (hu : 0 < u) : (u ^ 2) ^ (-1 / 2 : ℝ) = u⁻¹ := by
  rw [show u ^ 2 = u ^ (2 : ℝ) by rw [Real.rpow_two]]
  rw [← Real.rpow_mul (le_of_lt hu)]
  norm_num
  rw [Real.rpow_neg_one]

lemma step1 (a : ℝ) :
    ∫ t in Ioi (0 : ℝ), integrand a t =
      ∫ u in Ioi (0 : ℝ), 2 * Real.exp (-a * (u ^ 2 + (u ^ 2)⁻¹)) := by
  rw [integral_sq_subst (integrand a)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := by simpa only [Set.mem_Ioi] using hu
  dsimp [integrand]
  rw [rpow_sq_half u hu']
  field_simp [hu'.ne']

lemma step2 (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), 2 * Real.exp (-a * (u ^ 2 + (u ^ 2)⁻¹)) =
      (2 * Real.exp (-2 * a)) * ∫ u in Ioi (0 : ℝ), G a u := by
  rw [← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := by simpa only [Set.mem_Ioi] using hu
  dsimp [G]
  have hid : u ^ 2 + (u ^ 2)⁻¹ = (u - u⁻¹) ^ 2 + 2 := by
    field_simp [hu'.ne']
    ring_nf
  rw [hid]
  have hsplit : -a * ((u - u⁻¹) ^ 2 + 2) = -a * (u - u⁻¹) ^ 2 + (-2 * a) := by ring
  rw [hsplit, Real.exp_add]
  ring

lemma inv_step (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), G a u =
      ∫ u in Ioi (0 : ℝ), (u ^ 2)⁻¹ * G a u := by
  rw [integral_inv_subst (G a)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := by simpa only [Set.mem_Ioi] using hu
  dsimp [G]
  have hneg : u⁻¹ - (u⁻¹)⁻¹ = -(u - u⁻¹) := by
    field_simp [hu'.ne']
    ring
  rw [hneg]
  ring_nf

lemma H_int (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u => (1 + (u ^ 2)⁻¹) * G a u) (Ioi (0 : ℝ)) := by
  have htmp : IntegrableOn
      (fun u => |1 + (u ^ 2)⁻¹| • Real.exp (-a * (u - u⁻¹) ^ 2)) (Ioi (0 : ℝ)) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u hu => deriv_sub_inv u hu) inj_sub_inv (fun x : ℝ => Real.exp (-a * x ^ 2))]
    rw [image_sub_inv]
    exact (integrable_exp_neg_mul_sq ha).integrableOn
  refine htmp.congr_fun (fun u hu => ?_) measurableSet_Ioi
  change |1 + (u ^ 2)⁻¹| * Real.exp (-a * (u - u⁻¹) ^ 2) =
    (1 + (u ^ 2)⁻¹) * G a u
  rw [abs_of_pos (by positivity : 0 < 1 + (u ^ 2)⁻¹)]
  rfl

lemma G_int (a : ℝ) (ha : 0 < a) : IntegrableOn (G a) (Ioi (0 : ℝ)) := by
  refine (H_int a ha).mono' ?_ ?_
  · change AEStronglyMeasurable (fun u : ℝ => Real.exp (-a * (u - u⁻¹) ^ 2))
      (volume.restrict (Ioi (0 : ℝ)))
    have hm : Measurable (fun u : ℝ => Real.exp (-a * (u - u⁻¹) ^ 2)) := by fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards with u
    have hGu : 0 ≤ G a u := (Real.exp_pos _).le
    have hw : (1 : ℝ) ≤ 1 + (u ^ 2)⁻¹ := by
      linarith [inv_nonneg.mpr (sq_nonneg u)]
    change ‖G a u‖ ≤ (1 + (u ^ 2)⁻¹) * G a u
    rw [Real.norm_eq_abs, abs_of_nonneg hGu]
    simpa using mul_le_mul_of_nonneg_right hw hGu

lemma u2G_int (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u => (u ^ 2)⁻¹ * G a u) (Ioi (0 : ℝ)) := by
  refine (H_int a ha).mono' ?_ ?_
  · change AEStronglyMeasurable
      (fun u : ℝ => (u ^ 2)⁻¹ * Real.exp (-a * (u - u⁻¹) ^ 2))
      (volume.restrict (Ioi (0 : ℝ)))
    have hm : Measurable (fun u : ℝ => (u ^ 2)⁻¹ * Real.exp (-a * (u - u⁻¹) ^ 2)) := by fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards with u
    have hGu : 0 ≤ G a u := (Real.exp_pos _).le
    have hw : (u ^ 2)⁻¹ ≤ 1 + (u ^ 2)⁻¹ := by linarith [inv_nonneg.mpr (sq_nonneg u)]
    change ‖(u ^ 2)⁻¹ * G a u‖ ≤ (1 + (u ^ 2)⁻¹) * G a u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg u)) hGu)]
    simpa using mul_le_mul_of_nonneg_right hw hGu

lemma twice_step (a : ℝ) (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), (1 + (u ^ 2)⁻¹) * G a u =
      2 * ∫ u in Ioi (0 : ℝ), G a u := by
  rw [show (fun u => (1 + (u ^ 2)⁻¹) * G a u) =
      fun u => G a u + (u ^ 2)⁻¹ * G a u by funext u; ring]
  rw [integral_add (G_int a ha) (u2G_int a ha)]
  rw [inv_step a]
  ring

lemma gauss_step (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), (1 + (u ^ 2)⁻¹) * G a u = Real.sqrt (Real.pi / a) := by
  calc
    ∫ u in Ioi (0 : ℝ), (1 + (u ^ 2)⁻¹) * G a u =
        ∫ x : ℝ, Real.exp (-a * x ^ 2) := by
      rw [integral_sub_inv_subst (fun x : ℝ => Real.exp (-a * x ^ 2))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      rfl
    _ = Real.sqrt (Real.pi / a) := integral_gaussian a

lemma integral_aux (a : ℝ) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), integrand a t = Real.sqrt (Real.pi / a) * Real.exp (-2 * a) := by
  have hGI : ∫ u in Ioi (0 : ℝ), G a u = Real.sqrt (Real.pi / a) / 2 := by
    nlinarith [twice_step a ha, gauss_step a]
  calc
    ∫ t in Ioi (0 : ℝ), integrand a t =
        (2 * Real.exp (-2 * a)) * ∫ u in Ioi (0 : ℝ), G a u := (step1 a).trans (step2 a)
    _ = (2 * Real.exp (-2 * a)) * (Real.sqrt (Real.pi / a) / 2) := by rw [hGI]
    _ = Real.sqrt (Real.pi / a) * Real.exp (-2 * a) := by ring

theorem putnam_1985_b5 :
    ∫ t in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * Real.exp (-(1985 : ℝ) * (t + t⁻¹)) =
      Real.sqrt (Real.pi / 1985) * Real.exp (-3970) := by
  change ∫ t in Ioi (0 : ℝ), integrand 1985 t =
    Real.sqrt (Real.pi / 1985) * Real.exp (-3970)
  rw [integral_aux (1985 : ℝ) (by norm_num)]
  norm_num

end
end Putnam.Y1985.B5
