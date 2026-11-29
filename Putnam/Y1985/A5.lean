import Putnam.Common

/-!
# Putnam 1985 — A5

Statement:
  \item[A--5]
  Let $I_m = \int_0^{2\pi} \cos(x)\cos(2x)\cdots \cos(mx)\,dx$. For
  which integers $m$, $1 \leq m \leq 10$ is $I_m \neq 0$?

The answer is $m = 3, 4, 7, 8$. Writing $\cos(kx) = (e^{ikx}+e^{-ikx})/2$
and expanding gives
$$
  2^m \prod_{k=1}^m \cos(kx) = \sum_{S \subseteq \{1,\dots,m\}}
    \cos\big((2\sum_{k\in S} k - T_m)x\big), \qquad T_m = \sum_{k=1}^m k.
$$
Hence $I_m = 2\pi N_m / 2^m$, where $N_m$ counts the subsets of
$\{1,\dots,m\}$ whose sum is $T_m/2$. Such a subset exists exactly when
$T_m$ is even, i.e. when $m \equiv 0, 3 \pmod 4$. Among $1 \le m \le 10$
this gives $m \in \{3,4,7,8\}$.

The Lean file uses indices $k = 0,\dots,m-1$ with frequency $k+1$.
-/

namespace Putnam.Y1985.A5

open scoped BigOperators Interval Real

noncomputable section

/-- The total frequency, $\sum_{k=1}^m k$. -/
def putnam_1985_a5_total (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, (k + 1)

/-- The frequency of the term indexed by $S$: $2\sum_{k\in S}(k+1) - T_m$. -/
def putnam_1985_a5_coeff (m : ℕ) (S : Finset ℕ) : ℤ :=
  (2 * (∑ k ∈ S, (k + 1 : ℕ)) : ℤ) - (putnam_1985_a5_total m : ℤ)

/-- $I_m = \int_0^{2\pi} \prod_{k=1}^m \cos(kx)\,dx$. -/
def putnam_1985_a5_I (m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi),
    ∏ k ∈ Finset.range m, Real.cos (((k + 1 : ℕ) : ℝ) * x)

/-- Euler's formula in the form $2\cos\theta = e^{-i\theta}(1+e^{2i\theta})$. -/
lemma putnam_1985_a5_two_cos_eq (θ : ℝ) :
    (2 : ℂ) * (Real.cos θ : ℂ) =
      Complex.exp (-((θ : ℂ) * Complex.I)) *
        (1 + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) := by
  have hcos : (2 : ℂ) * (Real.cos θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_cos]
    simp [Complex.cos]
    ring
  rw [hcos, mul_add]
  have hmul : Complex.exp (-((θ : ℂ) * Complex.I)) *
      Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    norm_num
    ring
  rw [hmul]
  ring

/-- The exponent arithmetic behind the product expansion. -/
lemma putnam_1985_a5_exponent_eq (m : ℕ) (S : Finset ℕ) (x : ℝ) :
   (∑ k ∈ S, (((2 * (((k + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) * Complex.I)) +
   (∑ k ∈ Finset.range m, (-(((((k + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) * Complex.I)) =
   (((putnam_1985_a5_coeff m S : ℝ) * x : ℝ) : ℂ) * Complex.I := by
  have hreal : (∑ k ∈ S, 2 * (((k + 1 : ℕ) : ℝ) * x)) +
        (∑ k ∈ Finset.range m, -(((k + 1 : ℕ) : ℝ) * x)) =
      (putnam_1985_a5_coeff m S : ℝ) * x := by
    rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    rw [Finset.sum_neg_distrib]
    rw [← Finset.sum_mul]
    push_cast [putnam_1985_a5_coeff, putnam_1985_a5_total]
    ring
  have hs1 : (∑ k ∈ S, (((2 * (((k + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) * Complex.I)) =
      ((∑ k ∈ S, 2 * (((k + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  have hs2 : (∑ k ∈ Finset.range m,
      (-(((((k + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) * Complex.I)) =
      ((∑ k ∈ Finset.range m, -(((k + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
    simp_rw [← Complex.ofReal_neg]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  rw [hs1, hs2, ← add_mul, ← Complex.ofReal_add, hreal]

/-- The product-to-sum expansion as an identity in $\mathbb C$. -/
lemma putnam_1985_a5_complex_expansion (m : ℕ) (x : ℝ) :
    ((2 : ℂ)^m) * (∏ k ∈ Finset.range m,
        (Real.cos (((k + 1 : ℕ) : ℝ) * x) : ℂ)) =
    ∑ S ∈ (Finset.range m).powerset,
        Complex.exp ((((putnam_1985_a5_coeff m S : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  let s := Finset.range m
  let θ : ℕ → ℝ := fun k => (((k + 1 : ℕ) : ℝ) * x)
  let z : ℕ → ℂ := fun k => Complex.exp (((2 * θ k : ℝ) : ℂ) * Complex.I)
  have hleft : ((2 : ℂ)^m) * (∏ k ∈ s, (Real.cos (θ k) : ℂ)) =
      ∏ k ∈ s, ((2 : ℂ) * (Real.cos (θ k) : ℂ)) := by
    rw [Finset.prod_mul_distrib]
    simp [s]
  change ((2 : ℂ)^m) * (∏ k ∈ s, (Real.cos (θ k) : ℂ)) = _
  rw [hleft]
  simp_rw [putnam_1985_a5_two_cos_eq]
  rw [Finset.prod_mul_distrib]
  have hneg : (∏ k ∈ s, Complex.exp (-((θ k : ℂ) * Complex.I))) =
      Complex.exp (∑ k ∈ s, -((θ k : ℂ) * Complex.I)) := by
    rw [Complex.exp_sum]
  rw [hneg]
  have hzprod : (∏ k ∈ s, (1 + z k)) = ∑ S ∈ s.powerset, ∏ k ∈ S, z k := by
    calc
      (∏ k ∈ s, (1 + z k)) = ∏ k ∈ s, (z k + 1) := by
        congr 1
        ext k
        ring
      _ = ∑ S ∈ s.powerset, (∏ k ∈ S, z k) * (∏ k ∈ s \ S, (1 : ℂ)) := by
        rw [Finset.prod_add]
      _ = ∑ S ∈ s.powerset, ∏ k ∈ S, z k := by simp
  rw [hzprod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hzS : (∏ k ∈ S, z k) =
      Complex.exp (∑ k ∈ S, (((2 * θ k : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.exp_sum]
  rw [hzS, ← Complex.exp_add]
  congr 1
  dsimp [θ]
  rw [add_comm]
  convert putnam_1985_a5_exponent_eq m S x using 1
  simp [s, neg_mul]

/-- $2^m \prod \cos(kx) = \sum_S \cos(c_S x)$ as a real identity. -/
lemma putnam_1985_a5_prod_cos_eq_sum (m : ℕ) (x : ℝ) :
    (∏ k ∈ Finset.range m, Real.cos (((k + 1 : ℕ) : ℝ) * x)) =
      (1 / (2 : ℝ)^m) * (∑ S ∈ (Finset.range m).powerset,
        Real.cos ((putnam_1985_a5_coeff m S : ℝ) * x)) := by
  have h := putnam_1985_a5_complex_expansion m x
  have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h2c, ← Complex.ofReal_pow, ← Complex.ofReal_prod] at h
  have hre := congrArg Complex.re h
  have hsumre :
      (∑ S ∈ (Finset.range m).powerset,
          Complex.exp ((((putnam_1985_a5_coeff m S : ℝ) * x : ℝ) : ℂ) * Complex.I)).re =
      ∑ S ∈ (Finset.range m).powerset,
          (Complex.exp ((((putnam_1985_a5_coeff m S : ℝ) * x : ℝ) : ℂ) * Complex.I)).re := by
    change Complex.reLm (∑ S ∈ (Finset.range m).powerset,
      Complex.exp ((((putnam_1985_a5_coeff m S : ℝ) * x : ℝ) : ℂ) * Complex.I)) =
      ∑ S ∈ (Finset.range m).powerset, Complex.reLm
        (Complex.exp ((((putnam_1985_a5_coeff m S : ℝ) * x : ℝ) : ℂ) * Complex.I))
    exact map_sum Complex.reLm _ _
  rw [Complex.mul_re, hsumre] at hre
  simp_rw [Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re] at hre
  simp only [zero_mul, sub_zero] at hre
  have hpos : (2 : ℝ)^m ≠ 0 := by positivity
  field_simp [hpos]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hre

/-- $\int_0^{2\pi}\cos(cx)\,dx$ vanishes for every nonzero integer $c$. -/
lemma putnam_1985_a5_integral_cos_int (c : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((c : ℝ) * x)) =
      if c = 0 then 2 * Real.pi else 0 := by
  by_cases hc : c = 0
  · subst c
    simp
  · simp [hc]
    have h := Real.sin_int_mul_pi (2 * c)
    convert h using 2
    norm_num; ring

/-- Integrating the expansion term by term gives the subset-count formula. -/
lemma putnam_1985_a5_integral_I (m : ℕ) :
    putnam_1985_a5_I m = (1 / (2 : ℝ)^m) *
      (∑ S ∈ (Finset.range m).powerset,
        (if putnam_1985_a5_coeff m S = 0 then 2 * Real.pi else 0)) := by
  unfold putnam_1985_a5_I
  simp_rw [putnam_1985_a5_prod_cos_eq_sum]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro S hS
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact putnam_1985_a5_integral_cos_int (putnam_1985_a5_coeff m S)
  · intro S hS
    have hcont : Continuous (fun x : ℝ =>
        Real.cos ((putnam_1985_a5_coeff m S : ℝ) * x)) := by fun_prop
    have hIcc : MeasureTheory.IntegrableOn
        (fun x : ℝ => Real.cos ((putnam_1985_a5_coeff m S : ℝ) * x))
        (Set.Icc (0 : ℝ) (2 * Real.pi)) MeasureTheory.volume :=
      hcont.integrableOn_Icc
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mp hIcc

/-- If $T_m$ is odd, no subset can have vanishing coefficient. -/
lemma putnam_1985_a5_coeff_ne_zero_of_odd_total
    (m : ℕ) (hodd : putnam_1985_a5_total m % 2 = 1) (S : Finset ℕ) :
    putnam_1985_a5_coeff m S ≠ 0 := by
  intro hc
  unfold putnam_1985_a5_coeff at hc
  have hEqZ : (2 * (∑ k ∈ S, (k + 1 : ℕ)) : ℤ) =
      (putnam_1985_a5_total m : ℤ) := by omega
  have hEqN : 2 * (∑ k ∈ S, (k + 1 : ℕ)) = putnam_1985_a5_total m := by
    exact_mod_cast hEqZ
  have hmod : (2 * (∑ k ∈ S, (k + 1 : ℕ))) % 2 =
      putnam_1985_a5_total m % 2 := by rw [hEqN]
  norm_num [hodd] at hmod

/-- Odd total frequency: $I_m = 0$. -/
lemma putnam_1985_a5_I_eq_zero_of_odd_total
    (m : ℕ) (hodd : putnam_1985_a5_total m % 2 = 1) :
    putnam_1985_a5_I m = 0 := by
  rw [putnam_1985_a5_integral_I]
  have hsum : (∑ S ∈ (Finset.range m).powerset,
      (if putnam_1985_a5_coeff m S = 0 then 2 * Real.pi else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    have hc := putnam_1985_a5_coeff_ne_zero_of_odd_total m hodd S
    simp [hc]
  rw [hsum, mul_zero]

/-- A single balanced subset already makes $I_m$ strictly positive. -/
lemma putnam_1985_a5_I_pos_of_exists (m : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range m) (hc : putnam_1985_a5_coeff m S = 0) :
    0 < putnam_1985_a5_I m := by
  rw [putnam_1985_a5_integral_I]
  have hle : 2 * Real.pi ≤ (∑ T ∈ (Finset.range m).powerset,
      (if putnam_1985_a5_coeff m T = 0 then 2 * Real.pi else 0)) := by
    calc
      2 * Real.pi = (if putnam_1985_a5_coeff m S = 0 then 2 * Real.pi else 0) := by
        simp [hc]
      _ ≤ ∑ T ∈ (Finset.range m).powerset,
          (if putnam_1985_a5_coeff m T = 0 then 2 * Real.pi else 0) := by
        exact Finset.single_le_sum
          (s := (Finset.range m).powerset)
          (f := fun T => if putnam_1985_a5_coeff m T = 0 then 2 * Real.pi else 0)
          (a := S)
          (by intro T hT; split_ifs <;> positivity)
          (Finset.mem_powerset.mpr hS)
  have hsumpos : 0 < (∑ T ∈ (Finset.range m).powerset,
      (if putnam_1985_a5_coeff m T = 0 then 2 * Real.pi else 0)) :=
    lt_of_lt_of_le Real.two_pi_pos hle
  have hcoefpos : 0 < (1 / (2 : ℝ)^m) := by positivity
  exact mul_pos hcoefpos hsumpos

/-- Among $1 \le m \le 10$, $I_m \ne 0$ exactly for $m = 3, 4, 7, 8$. -/
theorem putnam_1985_a5 (m : ℕ) (hm1 : 1 ≤ m) (hm10 : m ≤ 10) :
    putnam_1985_a5_I m ≠ 0 ↔ m = 3 ∨ m = 4 ∨ m = 7 ∨ m = 8 := by
  constructor
  · intro hne
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
        m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hz := putnam_1985_a5_I_eq_zero_of_odd_total 1 (by norm_num [putnam_1985_a5_total])
      exact (hne hz).elim
    · have hz := putnam_1985_a5_I_eq_zero_of_odd_total 2 (by norm_num [putnam_1985_a5_total])
      exact (hne hz).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have hz := putnam_1985_a5_I_eq_zero_of_odd_total 5 (by norm_num [putnam_1985_a5_total])
      exact (hne hz).elim
    · have hz := putnam_1985_a5_I_eq_zero_of_odd_total 6 (by norm_num [putnam_1985_a5_total])
      exact (hne hz).elim
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · have hz := putnam_1985_a5_I_eq_zero_of_odd_total 9 (by norm_num [putnam_1985_a5_total])
      exact (hne hz).elim
    · have hz := putnam_1985_a5_I_eq_zero_of_odd_total 10 (by norm_num [putnam_1985_a5_total])
      exact (hne hz).elim
  · intro hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ne_of_gt (putnam_1985_a5_I_pos_of_exists 3 ({2} : Finset ℕ) (by decide)
        (by norm_num [putnam_1985_a5_coeff, putnam_1985_a5_total]))
    · exact ne_of_gt (putnam_1985_a5_I_pos_of_exists 4 ({0, 3} : Finset ℕ) (by decide)
        (by norm_num [putnam_1985_a5_coeff, putnam_1985_a5_total]))
    · exact ne_of_gt (putnam_1985_a5_I_pos_of_exists 7 ({0, 5, 6} : Finset ℕ) (by decide)
        (by norm_num [putnam_1985_a5_coeff, putnam_1985_a5_total]))
    · exact ne_of_gt (putnam_1985_a5_I_pos_of_exists 8 ({2, 6, 7} : Finset ℕ) (by decide)
        (by norm_num [putnam_1985_a5_coeff, putnam_1985_a5_total]))

end
end Putnam.Y1985.A5
