import Putnam.Common

set_option maxHeartbeats 1000000

/-!
# Putnam 1985 — B6

Statement:
  \item[B--6]
  Let $G$ be a finite set of real $n\times n$ matrices $\{M_i\}$, $1
  \leq i \leq r$, which form a group under matrix
  multiplication. Suppose that $\sum_{i=1}^r \mathrm{tr}(M_i)=0$, where
  $\mathrm{tr}(A)$
  denotes the trace of the matrix $A$. Prove that $\sum_{i=1}^r M_i$ is
  the $n \times n$ zero matrix.

Let $S=\sum_{g\in G} g$. Left multiplication by any $h\in G$ permutes $G$, so
$hS=S$ and therefore $S^2=|G|\,S$. Thus $P=|G|^{-1}S$ is idempotent, and
$\operatorname{tr}(P)=|G|^{-1}\sum_g \operatorname{tr}(g)=0$. An idempotent
endomorphism of a finite-dimensional real vector space with trace zero is the
zero map (its trace equals the dimension of its range), so $P=0$ and hence
$S=0$.

Formalization: $G$ is a finite subgroup of the units of the matrix monoid.
The idempotent-trace lemma used is
`LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero`, applied to
`Matrix.toLin' P`, together with `Matrix.trace_toLin'_eq`.
-/

namespace Putnam.Y1985.B6

/-- Matrix underlying a unit of the matrix monoid. -/
abbrev mat {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ := g

theorem putnam_1985_b6 {n : ℕ} (H : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ) [Fintype H]
    (htr : (∑ g : H, (mat (g : (Matrix (Fin n) (Fin n) ℝ)ˣ)).trace) = 0) :
    ∑ g : H, mat (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) = 0 := by
  let S : Matrix (Fin n) (Fin n) ℝ := ∑ g : H, mat (g : (Matrix (Fin n) (Fin n) ℝ)ˣ)
  have hleft (h : H) : mat (h : (Matrix (Fin n) (Fin n) ℝ)ˣ) * S = S := by
    dsimp [S]
    rw [Finset.mul_sum]
    have hsum := Equiv.sum_comp (Equiv.mulLeft h)
      (fun g : H => mat (g : (Matrix (Fin n) (Fin n) ℝ)ˣ))
    simpa [mat] using hsum
  have hSsq : S * S = (Fintype.card H : ℝ) • S := by
    calc
      S * S = ∑ h : H, mat (h : (Matrix (Fin n) (Fin n) ℝ)ˣ) * S := by
        dsimp [S]
        rw [Finset.sum_mul]
      _ = ∑ h : H, S := by
        apply Finset.sum_congr rfl
        intro h hh
        exact hleft h
      _ = (Fintype.card H : ℝ) • S := by simp [Nat.cast_smul_eq_nsmul]
  let c : ℝ := (Fintype.card H : ℝ)
  have hcpos : 0 < c := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : H)⟩)
  let P : Matrix (Fin n) (Fin n) ℝ := c⁻¹ • S
  have hPidem : P * P = P := by
    dsimp [P]
    calc
      (c⁻¹ • S) * (c⁻¹ • S) = c⁻¹ • (S * (c⁻¹ • S)) := by rw [Matrix.smul_mul]
      _ = c⁻¹ • (c⁻¹ • (S * S)) := by rw [Matrix.mul_smul]
      _ = c⁻¹ • (c⁻¹ • ((Fintype.card H : ℝ) • S)) := by rw [hSsq]
      _ = c⁻¹ • S := by
        simp [c, smul_smul, hcpos.ne']
  have htrS : S.trace = 0 := by
    dsimp [S]
    rw [Matrix.trace_sum]
    simpa using htr
  have htrP : P.trace = 0 := by
    dsimp [P]
    rw [Matrix.trace_smul]
    rw [htrS]
    simp
  let e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' P
  have hidem_e : IsIdempotentElem e := by
    rw [isIdempotentElem_iff]
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = Matrix.toLin' P
    rw [← Matrix.toLin'_mul, hPidem]
  have htrace_e : LinearMap.trace ℝ (Fin n → ℝ) e = 0 := by
    dsimp [e]
    rw [Matrix.trace_toLin'_eq, htrP]
  have hezero : e = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hidem_e htrace_e
  have hPzero : P = 0 := Matrix.toLin'.injective (by simpa [e] using hezero)
  have hSfromP : S = c • P := by
    dsimp [P]
    rw [smul_smul, mul_inv_cancel₀ hcpos.ne']
    simp
  change S = 0
  rw [hSfromP, hPzero]
  simp

end Putnam.Y1985.B6
