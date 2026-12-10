import Putnam.Common

/-!
# Putnam 1986 — B6

Statement:
  \item[B--6]
  Suppose $A,B,C,D$ are $n \times n$ matrices with entries in a field
  $F$, satisfying the conditions that $AB^T$ and $CD^T$ are symmetric and
  $AD^T - BC^T = I$. Here $I$ is the $n \times n$ identity matrix, and
  if $M$ is an $n \times n$ matrix, $M^T$ is its transpose. Prove that
  $A^T D - C^T B = I$.

Formalization: `n` is an arbitrary finite index type (`Fintype n`,
`DecidableEq n`), `F` is a field, and `Mᵀ` is `Matrix.transpose M`.
"`AB^T` is symmetric" is stated as `A * Bᵀ = B * Aᵀ`, and likewise for `CD^T`;
`I` is `1`.

The proof is the standard block-matrix argument.  For the `2n × 2n` matrices

  P = ![A B; C D]   and   Q = ![Dᵀ -Bᵀ; -Cᵀ Aᵀ]

the symmetry hypotheses and `ADᵀ - BCᵀ = I` give `P * Q = 1`.  A square
matrix over a field with a right inverse also has a left inverse
(`Matrix.mul_eq_one_comm`), so `Q * P = 1`; transposing yields `Pᵀ * Qᵀ = 1`,
and the top-left block of that identity is `Aᵀ * D - Cᵀ * B = 1`.
-/

namespace Putnam.Y1986.B6

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- **Putnam 1986 B6.**  If `ABᵀ` and `CDᵀ` are symmetric and
`A * Dᵀ - B * Cᵀ = 1`, then `Aᵀ * D - Cᵀ * B = 1`. -/
theorem putnam_1986_b6 (A B C D : Matrix n n F)
    (hAB : A * Bᵀ = B * Aᵀ) (hCD : C * Dᵀ = D * Cᵀ)
    (hAD : A * Dᵀ - B * Cᵀ = 1) :
    Aᵀ * D - Cᵀ * B = 1 := by
  -- The two block matrices, related by the "symplectic" twist of the transpose.
  set P : Matrix (n ⊕ n) (n ⊕ n) F := fromBlocks A B C D with hP
  set Q : Matrix (n ⊕ n) (n ⊕ n) F := fromBlocks Dᵀ (-Bᵀ) (-Cᵀ) Aᵀ with hQ
  -- The transposed hypothesis, needed for the bottom-right block of `P * Q`.
  have hADt : D * Aᵀ - C * Bᵀ = 1 := by
    simpa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one]
      using congrArg Matrix.transpose hAD
  -- `P * Q = 1`: the off-diagonal blocks vanish by symmetry of `ABᵀ`, `CDᵀ`.
  have hPQ : P * Q = 1 := by
    rw [hP, hQ, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [mul_neg, sub_eq_add_neg] using hAD
    · simp [mul_neg, hAB]
    · simp [mul_neg, hCD]
    · simpa [mul_neg, sub_eq_add_neg, add_comm] using hADt
  -- A right inverse is a left inverse for square matrices over a field.
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have hone : toBlocks₁₁ (1 : Matrix (n ⊕ n) (n ⊕ n) F) = 1 := by
    ext i j
    simp [toBlocks₁₁, Matrix.one_apply]
  -- Transposing `Q * P = 1` and expanding gives `Pᵀ * Qᵀ = 1`.
  have hT : (fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ) * (fromBlocks D (-C) (-B) A) = 1 := by
    simpa [hP, hQ, fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_one]
      using congrArg Matrix.transpose hQP
  -- The top-left block of `Pᵀ * Qᵀ` is exactly `Aᵀ * D - Cᵀ * B`.
  have h11 := congrArg toBlocks₁₁ hT
  rw [hone] at h11
  ext i j
  have h := congrFun (congrFun h11 i) j
  simpa [toBlocks₁₁, fromBlocks_multiply, mul_neg, sub_eq_add_neg, Matrix.add_apply]
    using h

end Putnam.Y1986.B6
