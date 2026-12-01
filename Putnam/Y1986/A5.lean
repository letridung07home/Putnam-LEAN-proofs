import Putnam.Common

/-!
# Putnam 1986 — A5

Statement:
  \item[A--5]
  Suppose $f_1(x), f_2(x), \dots, f_n(x)$ are functions of $n$ real
  variables $x = (x_1, \dots, x_n)$ with continuous second-order partial
  derivatives everywhere on $\mathbb{R}^n$. Suppose further that there are
  constants $c_{ij}$ such that
  \[
  \frac{\partial f_i}{\partial x_j} - \frac{\partial f_j}{\partial x_i}
  = c_{ij}
  \]
  for all $i$ and $j$, $1\leq i \leq n$, $1 \leq j \leq n$. Prove that
  there is a function $g(x)$ on $\mathbb{R}^n$ such that $f_i + \partial
  g/\partial x_i$ is linear for all $i$, $1 \leq i \leq n$. (A linear
  function is one of the form
  \[
  a_0 + a_1 x_1 + a_2 x_2 + \cdots + a_n x_n.)
  \]

The proof corrects $f_i$ by the linear function $\frac12 \sum_j c_{ij}x_j$.
The resulting vector field is closed, so the Poincaré lemma for 1-forms on
the convex set $\mathbb{R}^n$ (mathlib's
`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`) supplies a potential
$g$. Then $f_i + \partial_i g = \frac12 \sum_j c_{ij}x_j$ is affine-linear.
-/

namespace Putnam.Y1986.A5

open scoped BigOperators

abbrev E (n : ℕ) := Fin n → ℝ

theorem putnam_1986_a5 (n : ℕ) (f : Fin n → E n → ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (f i))
    (c : Fin n → Fin n → ℝ)
    (hc : ∀ i j x, fderiv ℝ (f i) x (Pi.single j (1 : ℝ)) -
        fderiv ℝ (f j) x (Pi.single i (1 : ℝ)) = c i j) :
    ∃ g : E n → ℝ, ∀ i, ∃ a0 : ℝ, ∃ a : Fin n → ℝ,
      ∀ x, f i x + fderiv ℝ g x (Pi.single i (1 : ℝ)) = a0 + ∑ j, a j * x j := by
  classical
  let F : Fin n → E n → ℝ := fun i x => (1 / 2 : ℝ) * (∑ j, c i j * x j) - f i x
  let ω : E n → E n →L[ℝ] ℝ := fun x =>
    ∑ i, (F i x) • (ContinuousLinearMap.proj i : E n →L[ℝ] ℝ)
  have hfdiff : ∀ i, Differentiable ℝ (f i) := fun i => (hf i).differentiable (by norm_num)
  have hAdiff : ∀ i, Differentiable ℝ (fun x : E n => (1 / 2 : ℝ) * ∑ j, c i j * x j) := by
    intro i
    fun_prop
  have hFdiff : ∀ i, Differentiable ℝ (F i) := by
    intro i
    dsimp [F]
    exact (hAdiff i).sub (hfdiff i)
  have hω_hasFDeriv (x : E n) : HasFDerivAt ω
      (∑ i, (fderiv ℝ (F i) x).smulRight
        (ContinuousLinearMap.proj i : E n →L[ℝ] ℝ)) x := by
    dsimp [ω]
    change HasFDerivAt (fun y : E n => ∑ i, F i y • (ContinuousLinearMap.proj i : E n →L[ℝ] ℝ))
      (∑ i, (fderiv ℝ (F i) x).smulRight
        (ContinuousLinearMap.proj i : E n →L[ℝ] ℝ)) x
    rw [show (fun y : E n => ∑ i, F i y • (ContinuousLinearMap.proj i : E n →L[ℝ] ℝ)) =
        ∑ i, (fun y : E n => F i y • (ContinuousLinearMap.proj i : E n →L[ℝ] ℝ)) by
          funext y
          simp]
    apply HasFDerivAt.sum
    intro i hi
    exact ((hFdiff i).differentiableAt.hasFDerivAt).smul_const
      (ContinuousLinearMap.proj i : E n →L[ℝ] ℝ)
  have hω_deriv (x : E n) :
      fderiv ℝ ω x = ∑ i, (fderiv ℝ (F i) x).smulRight
        (ContinuousLinearMap.proj i : E n →L[ℝ] ℝ) :=
    (hω_hasFDeriv x).fderiv
  have hω_diff : Differentiable ℝ ω := by
    intro x
    exact ⟨_, hω_hasFDeriv x⟩
  have hAderiv (i : Fin n) (x : E n) :
      fderiv ℝ (fun x : E n => (1 / 2 : ℝ) * ∑ j, c i j * x j) x =
        (1 / 2 : ℝ) • (∑ j, c i j • (ContinuousLinearMap.proj j : E n →L[ℝ] ℝ)) := by
    apply HasFDerivAt.fderiv
    apply HasFDerivAt.const_mul
    rw [show (fun y : E n => ∑ j, c i j * y j) =
        ∑ j, (fun y : E n => c i j * y j) by
          funext y
          simp]
    apply HasFDerivAt.sum
    intro j hj
    simpa using ((ContinuousLinearMap.proj j : E n →L[ℝ] ℝ).hasFDerivAt.const_mul (c i j))
  have hF_deriv (i : Fin n) (x v : E n) :
      fderiv ℝ (F i) x v = (1 / 2 : ℝ) * (∑ j, c i j * v j) - fderiv ℝ (f i) x v := by
    change (fderiv ℝ ((fun x : E n => (1 / 2 : ℝ) * ∑ j, c i j * x j) - f i) x) v =
      (1 / 2 : ℝ) * (∑ j, c i j * v j) - fderiv ℝ (f i) x v
    rw [fderiv_sub (hAdiff i).differentiableAt (hfdiff i).differentiableAt]
    simp only [sub_apply]
    congr 1
    rw [hAderiv i x]
    simp [Finset.mul_sum]
  have hf_expand (i : Fin n) (a v : E n) :
      fderiv ℝ (f i) a v = ∑ j, v j * fderiv ℝ (f i) a (Pi.single j (1 : ℝ)) := by
    calc
      fderiv ℝ (f i) a v = fderiv ℝ (f i) a
          (∑ j, v j • Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) := by
            conv_lhs => rw [pi_eq_sum_univ' v]
      _ = ∑ j, v j * fderiv ℝ (f i) a (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) := by
            simp
  have hsymm : ∀ a : E n, ∀ v w : E n,
      (fderiv ℝ ω a v) w = (fderiv ℝ ω a w) v := by
    intro a v w
    rw [hω_deriv]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [show (∑ x, fderiv ℝ (F x) a v * w x) =
        ∑ i, ((1 / 2 : ℝ) * ∑ j, c i j * v j - fderiv ℝ (f i) a v) * w i by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hF_deriv]]
    rw [show (∑ x, fderiv ℝ (F x) a w * v x) =
        ∑ i, ((1 / 2 : ℝ) * ∑ j, c i j * w j - fderiv ℝ (f i) a w) * v i by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hF_deriv]]
    let d : Fin n → Fin n → ℝ := fun i j => fderiv ℝ (f i) a (Pi.single j (1 : ℝ))
    have hd (i j : Fin n) : d i j - d j i = c i j := by
      dsimp [d]
      exact hc i j a
    have hcneg (i j : Fin n) : c j i = -c i j := by
      have h1 := hd i j
      have h2 := hd j i
      linarith
    rw [show (∑ i, ((1 / 2 : ℝ) * ∑ j, c i j * v j - fderiv ℝ (f i) a v) * w i) =
        ∑ i, ∑ j, v j * w i * (c i j / 2 - d i j) by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hf_expand]
          dsimp [d]
          rw [sub_mul, mul_assoc, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          ring]
    rw [show (∑ i, ((1 / 2 : ℝ) * ∑ j, c i j * w j - fderiv ℝ (f i) a w) * v i) =
        ∑ i, ∑ j, w j * v i * (c i j / 2 - d i j) by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hf_expand]
          dsimp [d]
          rw [sub_mul, mul_assoc, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          ring]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hfac : c i j / 2 - d i j = c j i / 2 - d j i := by
      have hij := hd i j
      have hji := hcneg i j
      linarith
    rw [hfac]
    ring
  obtain ⟨g, hg⟩ := Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric
    (convex_univ : Convex ℝ (Set.univ : Set (E n))) isOpen_univ
    (by simpa [differentiableOn_univ] using hω_diff) (by intro a ha; exact hsymm a)
  refine ⟨g, ?_⟩
  intro i
  refine ⟨0, fun j => c i j / 2, ?_⟩
  intro x
  have hfdg : fderiv ℝ g x = ω x := (hg x (Set.mem_univ x)).fderiv
  have hω_apply : ω x (Pi.single i (1 : ℝ)) = F i x := by
    dsimp [ω]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [show F i x = F i x * Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ) i by simp]
    apply Fintype.sum_eq_single i
    intro b hbi
    simp [Pi.single_eq_of_ne hbi]
  rw [hfdg, hω_apply]
  dsimp [F]
  rw [show f i x + ((1 / 2 : ℝ) * (∑ j, c i j * x j) - f i x) =
      (1 / 2 : ℝ) * (∑ j, c i j * x j) by ring]
  rw [Finset.mul_sum]
  rw [zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  ring

end Putnam.Y1986.A5
