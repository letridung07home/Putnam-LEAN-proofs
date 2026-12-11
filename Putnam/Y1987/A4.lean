import Putnam.Common

/-!
# Putnam 1987 — A4

Statement:
  \item[A--4]
  Let $P$ be a polynomial, with real coefficients, in three variables and $F$ be
  a function of two variables such that
  \[ P(ux, uy, uz) = u^2 F(y-x, z-x) \quad \mbox{for all real $x,y,z,u$}, \]
  and such that $P(1,0,0)=4$, $P(0,1,0)=5$, and $P(0,0,1)=6$. Also let $A,B,C$
  be complex numbers with $P(A,B,C)=0$ and $|B-A|=10$. Find $|C-A|$.

Answer: `|C - A| = 5 * sqrt 30 / 3`.

Formalization: `P` is an `MvPolynomial (Fin 3) ℝ` and `F : ℝ → ℝ → ℝ`.  The
hypothesis `P (ux) (uy) (uz) = u^2 * F (y - x) (z - x)` makes `P` homogeneous of
degree two and invariant under `(x, y, z) ↦ (x + t, y + t, z + t)`, so write
`a = y - x`, `b = z - x`; then `P` is a quadratic form `5 a^2 - 7 a b + 6 b^2` in
the offsets.  Evaluating at `(A, B, C)` over `ℂ` and putting `t = (C - A)/(B - A)`
gives `6 t^2 - 7 t + 5 = 0`, whose roots both have modulus `sqrt (5/6)`; hence
`|C - A| = 10 * sqrt (5/6) = 5 * sqrt 30 / 3`.
-/

open MvPolynomial

namespace Putnam.Y1987.A4

/-- The exponent vectors of total degree two in two variables are exactly the
three monomials `X^2`, `XY`, `Y^2`. -/
lemma putnam_1987_a4_aux1 {d : Fin 2 →₀ ℕ} (hd : d.degree = 2) :
    d = Finsupp.single (0 : Fin 2) 2 ∨
      d = Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ∨
        d = Finsupp.single (1 : Fin 2) 2 := by
  have hsum : d 0 + d 1 = 2 := by
    rw [← Fin.sum_univ_two, ← Finsupp.degree_eq_sum, hd]
  have hd1 : d 1 = 2 - d 0 := by omega
  have h0le : d 0 ≤ 2 := by omega
  have hcases : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by omega
  rcases hcases with h0 | h0 | h0
  · right; right
    refine Finsupp.ext fun i => ?_
    fin_cases i
    · simp [h0]
    · have h1 : d 1 = 2 := by omega
      simp [h1]
  · right; left
    refine Finsupp.ext fun i => ?_
    fin_cases i
    · simp [h0]
    · have h1 : d 1 = 1 := by omega
      simp [h1]
  · left
    refine Finsupp.ext fun i => ?_
    fin_cases i
    · simp [h0]
    · have h1 : d 1 = 0 := by omega
      simp [h1]

/-- Univariate coefficient extraction.  If `∑ i ≤ N, c i * u ^ i = u ^ 2 * S` for
all real `u`, then all coefficients except the `u ^ 2` one vanish. -/
lemma putnam_1987_a4_aux5 {N : ℕ} {c : ℕ → ℝ} {S : ℝ}
    (h : ∀ u : ℝ, ∑ i ∈ Finset.range (N + 1), c i * u ^ i = u ^ 2 * S) :
    ∀ k ≤ N, k ≠ 2 → c k = 0 := by
  intro k hk hk2
  set g : MvPolynomial (Fin 1) ℝ := ∑ i ∈ Finset.range (N + 1),
    MvPolynomial.monomial (Finsupp.single (0 : Fin 1) i) (c i) with hg
  have hev : ∀ u : ℝ, g.eval (![u] : Fin 1 → ℝ) = u ^ 2 * S := by
    intro u
    have h1 : g.eval (![u] : Fin 1 → ℝ) = ∑ i ∈ Finset.range (N + 1), c i * u ^ i := by
      rw [hg, MvPolynomial.eval_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [MvPolynomial.eval_monomial, Finsupp.prod_single_index (by simp)]
      simp
    rw [h1, h u]
  have hg' : g = MvPolynomial.C S * MvPolynomial.X 0 ^ 2 := by
    apply MvPolynomial.funext
    intro p
    have hp : p = (![p 0] : Fin 1 → ℝ) := by funext i; fin_cases i; rfl
    rw [hp, hev (p 0)]
    simp
    ring
  have h1 : g.coeff (Finsupp.single (0 : Fin 1) k) = c k := by
    rw [hg, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single k]
    · rw [MvPolynomial.coeff_monomial]
      simp
    · intro i _ hik
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hh
      · exact absurd (Finsupp.single_injective (0 : Fin 1) hh) hik
      · rfl
    · intro hknot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hknot
  have h2 : ∀ e : Fin 1 →₀ ℕ, e ≠ Finsupp.single (0 : Fin 1) 2 →
      (MvPolynomial.C S * MvPolynomial.X (0 : Fin 1) ^ 2).coeff e = 0 := by
    intro e he
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    split_ifs with hh
    · exact absurd hh.symm he
    · ring
  have hkne : Finsupp.single (0 : Fin 1) k ≠ Finsupp.single (0 : Fin 1) 2 := by
    intro hh
    exact hk2 (Finsupp.single_injective (0 : Fin 1) hh)
  calc c k = g.coeff (Finsupp.single (0 : Fin 1) k) := h1.symm
    _ = (MvPolynomial.C S * MvPolynomial.X (0 : Fin 1) ^ 2).coeff (Finsupp.single (0 : Fin 1) k) := by
        rw [hg']
    _ = 0 := h2 _ hkne

/-- A polynomial whose evaluations scale quadratically is homogeneous of degree 2. -/
lemma putnam_1987_a4_aux6 {σ : Type*} (q : MvPolynomial σ ℝ)
    (h : ∀ (u : ℝ) (p : σ → ℝ), q.eval (u • p) = u ^ 2 * q.eval p) :
    q.IsHomogeneous 2 := by
  classical
  have hsum : q = ∑ i ∈ Finset.range (q.totalDegree + 1),
      MvPolynomial.homogeneousComponent i q := (MvPolynomial.sum_homogeneousComponent q).symm
  have hzero : ∀ k, k ≠ 2 → MvPolynomial.homogeneousComponent k q = 0 := by
    intro k hk
    rcases Nat.lt_or_ge q.totalDegree k with hlt | hge
    · exact MvPolynomial.homogeneousComponent_eq_zero k q hlt
    · apply MvPolynomial.IsHomogeneous.eq_zero_of_forall_eval_eq_zero
        (MvPolynomial.homogeneousComponent_isHomogeneous k q)
      intro p
      refine putnam_1987_a4_aux5 (N := q.totalDegree) (c := fun i => (MvPolynomial.homogeneousComponent i q).eval p)
        (S := q.eval p) ?_ k hge hk
      intro u
      have hstep : ∀ i ∈ Finset.range (q.totalDegree + 1),
          (MvPolynomial.homogeneousComponent i q).eval p * u ^ i
            = (MvPolynomial.homogeneousComponent i q).eval (u • p) := by
        intro i _
        rw [MvPolynomial.IsHomogeneous.eval_smul
          (MvPolynomial.homogeneousComponent_isHomogeneous i q) u p]
        ring
      calc ∑ i ∈ Finset.range (q.totalDegree + 1),
            (MvPolynomial.homogeneousComponent i q).eval p * u ^ i
          = ∑ i ∈ Finset.range (q.totalDegree + 1),
              (MvPolynomial.homogeneousComponent i q).eval (u • p) := Finset.sum_congr rfl hstep
        _ = (∑ i ∈ Finset.range (q.totalDegree + 1),
              MvPolynomial.homogeneousComponent i q).eval (u • p) := by
            rw [MvPolynomial.eval_sum]
        _ = q.eval (u • p) :=
            congrArg (fun z => MvPolynomial.eval (u • p) z) hsum.symm
        _ = u ^ 2 * q.eval p := h u p
  have hq' : q = MvPolynomial.homogeneousComponent 2 q := by
    conv_lhs => rw [hsum]
    by_cases hmem : 2 ∈ Finset.range (q.totalDegree + 1)
    · exact Finset.sum_eq_single 2 (fun i _ hi2 => hzero i hi2) (fun hcontra => absurd hmem hcontra)
    · have hnot : ∀ i ∈ Finset.range (q.totalDegree + 1),
          MvPolynomial.homogeneousComponent i q = 0 := by
        intro i hi
        exact hzero i (by rintro rfl; exact hmem hi)
      rw [Finset.sum_eq_zero hnot]
      exact (MvPolynomial.homogeneousComponent_eq_zero 2 q (by
        have : ¬ (2 < q.totalDegree + 1) := by simpa [Finset.mem_range] using hmem
        omega)).symm
  rw [hq']
  exact MvPolynomial.homogeneousComponent_isHomogeneous 2 q

lemma putnam_1987_a4_aux2 (c a b : ℝ) :
    (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) c).eval (![a, b] : Fin 2 → ℝ)
      = c * a ^ 2 := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_single_index (by simp)]
  simp

lemma putnam_1987_a4_aux3 (c a b : ℝ) :
    (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) c).eval (![a, b] : Fin 2 → ℝ)
      = c * b ^ 2 := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_single_index (by simp)]
  simp

lemma putnam_1987_a4_aux4 (c a b : ℝ) :
    (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) c).eval
      (![a, b] : Fin 2 → ℝ) = c * (a * b) := by
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_add_index (by simp) (by intro i _ x y; simp [pow_add]),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  simp

/-- A homogeneous degree-two polynomial in two variables is a quadratic form
interpolating the values at `(1,0)`, `(0,1)`, `(1,1)`. -/
lemma putnam_1987_a4_aux7 {q : MvPolynomial (Fin 2) ℝ} (hq : q.IsHomogeneous 2) :
    ∀ a b : ℝ, q.eval ![a, b] = q.eval ![1, 0] * a ^ 2
      + (q.eval ![1, 1] - q.eval ![1, 0] - q.eval ![0, 1]) * (a * b)
      + q.eval ![0, 1] * b ^ 2 := by
  have hpoly : q =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) (q.coeff (Finsupp.single (0 : Fin 2) 2))
      + MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)
          (q.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1))
      + MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) (q.coeff (Finsupp.single (1 : Fin 2) 2)) := by
    ext d
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
    simp [MvPolynomial.coeff_monomial]
    by_cases hdeg : d.degree = 2
    · rcases putnam_1987_a4_aux1 hdeg with rfl | rfl | rfl
      · have h1 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)
            ≠ Finsupp.single (0 : Fin 2) 2 := by
          intro hh
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hh
          simp at this
        have h2 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 2 := by
          intro hh
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hh
          simp at this
        simp [h1, h2]
      · have h1 : Finsupp.single (0 : Fin 2) 2
            ≠ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) := by
          intro hh
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hh
          simp at this
        have h2 : Finsupp.single (1 : Fin 2) 2
            ≠ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) := by
          intro hh
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hh
          simp at this
        simp [h1, h2]
      · have h1 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 2 := by
          intro hh
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hh
          simp at this
        have h2 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)
            ≠ Finsupp.single (1 : Fin 2) 2 := by
          intro hh
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hh
          simp at this
        simp [h1, h2]
    · have hz : q.coeff d = 0 := hq.coeff_eq_zero hdeg
      have h1 : Finsupp.single (0 : Fin 2) 2 ≠ d := by
        intro hh
        exact hdeg (by rw [← hh]; simp)
      have h2 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) ≠ d := by
        intro hh
        apply hdeg
        rw [← hh, Finsupp.degree_eq_sum, Fin.sum_univ_two]
        simp
      have h3 : Finsupp.single (1 : Fin 2) 2 ≠ d := by
        intro hh
        exact hdeg (by rw [← hh]; simp)
      simp [hz, h1, h2, h3]
  have heval : ∀ a b : ℝ, q.eval ![a, b] =
      q.coeff (Finsupp.single (0 : Fin 2) 2) * a ^ 2
      + q.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) * (a * b)
      + q.coeff (Finsupp.single (1 : Fin 2) 2) * b ^ 2 := by
    intro a b
    conv_lhs => rw [hpoly]
    rw [MvPolynomial.eval_add, MvPolynomial.eval_add,
      putnam_1987_a4_aux2 (q.coeff (Finsupp.single (0 : Fin 2) 2)) a b,
      putnam_1987_a4_aux4 (q.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)) a b,
      putnam_1987_a4_aux3 (q.coeff (Finsupp.single (1 : Fin 2) 2)) a b]
  have h10 : q.coeff (Finsupp.single (0 : Fin 2) 2) = q.eval ![1, 0] := by
    have h := heval 1 0
    simp at h
    linarith
  have h01 : q.coeff (Finsupp.single (1 : Fin 2) 2) = q.eval ![0, 1] := by
    have h := heval 0 1
    simp at h
    linarith
  have h11 : q.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)
      = q.eval ![1, 1] - q.eval ![1, 0] - q.eval ![0, 1] := by
    have h := heval 1 1
    rw [h10, h01] at h
    simp at h
    linarith
  intro a b
  rw [heval a b, h10, h01, h11]

/-- The modulus of a complex root of `6t^2 - 7t + 5`. -/
lemma putnam_1987_a4_aux8 {t : ℂ} (h : 6 * t ^ 2 - 7 * t + 5 = 0) : ‖t‖ ^ 2 = 5 / 6 := by
  have hre : 6 * (t.re * t.re - t.im * t.im) - 7 * t.re + 5 = 0 := by
    have h' := congrArg Complex.re h
    simp [Complex.mul_re, Complex.mul_im, pow_two] at h'
    linarith
  have him : 12 * (t.re * t.im) - 7 * t.im = 0 := by
    have h' := congrArg Complex.im h
    simp [Complex.mul_re, Complex.mul_im, pow_two] at h'
    linarith
  have hnorm : ‖t‖ ^ 2 = t.re * t.re + t.im * t.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rcases mul_eq_zero.mp (show t.im * (12 * t.re - 7) = 0 by linarith) with h1 | h1
  · have h2 : 6 * (t.re * t.re) - 7 * t.re + 5 = 0 := by
      rw [h1] at hre
      linarith
    nlinarith [sq_nonneg (t.re - 7 / 12)]
  · have hx : 12 * t.re = 7 := by linarith
    rw [hnorm]
    nlinarith

theorem putnam_1987_a4 (P : MvPolynomial (Fin 3) ℝ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ (x y z u : ℝ), P.eval ![u * x, u * y, u * z] = u ^ 2 * F (y - x) (z - x))
    (h1 : P.eval ![1, 0, 0] = 4)
    (h2 : P.eval ![0, 1, 0] = 5)
    (h3 : P.eval ![0, 0, 1] = 6)
    (A B C : ℂ)
    (hABC : (P.map (algebraMap ℝ ℂ)).eval (![A, B, C] : Fin 3 → ℂ) = 0)
    (hAB : ‖B - A‖ = 10) :
    ‖C - A‖ = 5 * Real.sqrt 30 / 3 := by
  -- The polynomial in the two offsets `y - x`, `z - x`.
  set q : MvPolynomial (Fin 2) ℝ := (MvPolynomial.finSuccEquiv ℝ 2 P).coeff 0 with hq_def
  have hqeval : ∀ a b : ℝ, P.eval ![0, a, b] = q.eval ![a, b] := by
    intro a b
    have h := MvPolynomial.eval_eq_eval_mv_eval' (R := ℝ) (n := 2) (![a, b] : Fin 2 → ℝ) 0 P
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
    simpa [hq_def] using h
  -- `q` scales quadratically, hence is homogeneous of degree two.
  have hqscale : ∀ (u : ℝ) (p : Fin 2 → ℝ), q.eval (u • p) = u ^ 2 * q.eval p := by
    intro u p
    have hp : p = (![p 0, p 1] : Fin 2 → ℝ) := by funext i; fin_cases i <;> rfl
    have hus : (u • p) = (![u * p 0, u * p 1] : Fin 2 → ℝ) := by
      rw [hp]
      funext i
      fin_cases i <;> simp
    rw [hus]
    calc q.eval ![u * p 0, u * p 1] = P.eval ![0, u * p 0, u * p 1] := (hqeval _ _).symm
      _ = u ^ 2 * F (p 0) (p 1) := by simpa using hF 0 (p 0) (p 1) u
      _ = u ^ 2 * (P.eval ![0, p 0, p 1]) := by
            have hh := hF 0 (p 0) (p 1) 1
            simp only [mul_zero, one_mul, sub_zero, one_pow, one_mul] at hh
            rw [hh]
      _ = u ^ 2 * (q.eval ![p 0, p 1]) := by rw [hqeval]
      _ = u ^ 2 * q.eval p := congrArg (fun z => u ^ 2 * q.eval z) hp.symm
  have hh : q.IsHomogeneous 2 := putnam_1987_a4_aux6 q hqscale
  have hq10 : q.eval ![1, 0] = 5 := by rw [← hqeval 1 0]; exact h2
  have hq01 : q.eval ![0, 1] = 6 := by rw [← hqeval 0 1]; exact h3
  have hq11 : q.eval ![1, 1] = 4 := by
    have hs := hh.eval_smul (-1 : ℝ) (![1, 1] : Fin 2 → ℝ)
    have hsm : ((-1 : ℝ) • (![1, 1] : Fin 2 → ℝ)) = (![-1, -1] : Fin 2 → ℝ) := by
      funext i
      fin_cases i <;> simp
    rw [hsm, neg_one_sq, one_mul] at hs
    have hA : P.eval ![0, -1, -1] = F (-1) (-1) := by simpa using hF 0 (-1) (-1) 1
    have hB : P.eval ![1, 0, 0] = F (-1) (-1) := by simpa using hF 1 0 0 1
    have hqne : q.eval ![-1, -1] = 4 := by rw [← hqeval (-1) (-1), hA, ← hB, h1]
    rw [← hs]
    exact hqne
  -- The values of `P` on the plane `x = 0`.
  have hquad : ∀ a b : ℝ, P.eval ![0, a, b] = 5 * a ^ 2 - 7 * (a * b) + 6 * b ^ 2 := by
    intro a b
    rw [hqeval a b, putnam_1987_a4_aux7 hh a b, hq10, hq01, hq11]
    ring
  -- `P` is translation invariant along the diagonal.
  have htrans : ∀ x y z : ℝ, P.eval ![x, y, z] = P.eval ![0, y - x, z - x] := by
    intro x y z
    have hA : P.eval ![x, y, z] = F (y - x) (z - x) := by simpa using hF x y z 1
    have hB : P.eval ![0, y - x, z - x] = F (y - x) (z - x) := by
      simpa using hF 0 (y - x) (z - x) 1
    rw [hA, hB]
  -- Hence `P` is an explicit quadratic form in the offsets.
  have hPR : P = MvPolynomial.C 5 * (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 2
      - MvPolynomial.C 7 * (MvPolynomial.X 1 - MvPolynomial.X 0)
        * (MvPolynomial.X 2 - MvPolynomial.X 0)
      + MvPolynomial.C 6 * (MvPolynomial.X 2 - MvPolynomial.X 0) ^ 2 := by
    apply MvPolynomial.funext
    intro v
    have hv : v = (![v 0, v 1, v 2] : Fin 3 → ℝ) := by funext i; fin_cases i <;> rfl
    rw [hv, htrans (v 0) (v 1) (v 2), hquad (v 1 - v 0) (v 2 - v 0)]
    simp
    ring
  -- Evaluate the identity at the complex point and solve the quadratic.
  have hCeq : (5 : ℂ) * (B - A) ^ 2 - 7 * (B - A) * (C - A) + 6 * (C - A) ^ 2 = 0 := by
    have h := hABC
    rw [hPR, MvPolynomial.eval_map] at h
    simpa using h
  have hAne : B - A ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hAB
    norm_num at hAB
  set t : ℂ := (C - A) / (B - A) with ht_def
  have ht_eq : C - A = t * (B - A) := by
    rw [ht_def]
    field_simp
  have hkey : (B - A) ^ 2 * (5 - 7 * t + 6 * t ^ 2) = 0 := by
    have h := hCeq
    rw [ht_eq] at h
    linear_combination h
  have htsq : 5 - 7 * t + 6 * t ^ 2 = 0 := by
    rcases mul_eq_zero.mp hkey with h' | h'
    · exact absurd h' (pow_ne_zero 2 hAne)
    · exact h'
  have htt : 6 * t ^ 2 - 7 * t + 5 = 0 := by linear_combination htsq
  have hnorm : ‖t‖ ^ 2 = 5 / 6 := putnam_1987_a4_aux8 htt
  have hnorm2 : ‖C - A‖ ^ 2 = 250 / 3 := by
    rw [ht_eq, norm_mul, mul_pow, hnorm, hAB]
    norm_num
  calc ‖C - A‖ = Real.sqrt (‖C - A‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (250 / 3) := by rw [hnorm2]
    _ = 5 * Real.sqrt 30 / 3 := by
        rw [show (250 / 3 : ℝ) = (5 * Real.sqrt 30 / 3) ^ 2 by
          have h30 : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
          nlinarith [h30, Real.sqrt_nonneg 30],
          Real.sqrt_sq (by positivity)]

end Putnam.Y1987.A4
