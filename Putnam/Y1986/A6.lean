import Putnam.Common

/-!
# Putnam 1986 — A6

Statement:
  \item[A--6]
  Let $a_1, a_2, \dots, a_n$ be real numbers, and let $b_1, b_2, \dots,
  b_n$ be distinct positive integers. Suppose that there is a polynomial
  $f(x)$ satisfying the identity
  \[
  (1-x)^n f(x) = 1 + \sum_{i=1}^n a_i x^{b_i}.
  \]
  Find a simple expression (not involving any sums) for $f(1)$ in terms
  of $b_1, b_2, \dots, b_n$ and $n$ (but independent of $a_1, a_2,
  \dots, a_n$).

The answer is $f(1) = b_1 b_2 \cdots b_n / n!$.  The proof applies the
Taylor expansion at $x=1$ to the polynomial identity, so the first $n$
coefficients of $t = x-1$ vanish and the $n$-th one is $(-1)^n f(1)$.
Writing $b^k$ as a combination of falling factorials via Stirling numbers
of the second kind converts these vanishing coefficient conditions into
power sums, and the polynomial $\prod_i (X - b_i)$ (whose coefficients at
$0$ and $n$ are $(-1)^n\prod_i b_i$ and $1$) ties them together.
-/

namespace Putnam.Y1986.A6

open scoped BigOperators
open Polynomial

theorem putnam_1986_a6 (n : ℕ) (a : Fin n → ℝ) (b : Fin n → ℕ)
    (hbpos : ∀ i, 0 < b i) (hbinj : Function.Injective b) (f : Polynomial ℝ)
    (hf : (1 - X) ^ n * f = 1 + ∑ i, C (a i) * X ^ (b i)) :
    f.eval 1 = (∏ i, (b i : ℝ)) / (n.factorial : ℝ) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp at hf ⊢
    rw [hf]
    simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let h : Polynomial ℝ := 1 + ∑ i, C (a i) * X ^ (b i)
  let T : Polynomial ℝ := (Polynomial.taylor 1) h
  have hT : T = (-X : Polynomial ℝ) ^ n * (Polynomial.taylor 1) f := by
    dsimp [T, h]
    rw [← hf]
    simp [Polynomial.taylor_mul, Polynomial.taylor_pow]
  have hnegpow : (-X : Polynomial ℝ) ^ n = C ((-1 : ℝ) ^ n) * X ^ n := by
    rw [neg_pow]
    simp
  have hcoeff_lt (k : ℕ) (hk : k < n) : T.coeff k = 0 := by
    rw [hT, hnegpow]
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp [not_le.mpr hk]
  have hcoeff_n : T.coeff n = (-1 : ℝ) ^ n * f.eval 1 := by
    rw [hT, hnegpow]
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp [Polynomial.taylor_coeff_zero]
  have hTcoeff (k : ℕ) (hk : 0 < k) : T.coeff k = ∑ i, a i * (b i).choose k := by
    dsimp [T, h]
    rw [map_add, Polynomial.coeff_add, map_sum]
    change ((Polynomial.taylor 1) 1 : Polynomial ℝ).coeff k +
      (Polynomial.lcoeff ℝ k) (∑ i, (Polynomial.taylor 1) (C (a i) * X ^ (b i))) =
      ∑ i, a i * (b i).choose k
    rw [map_sum]
    simp [Polynomial.lcoeff_apply, Polynomial.taylor_one, Polynomial.coeff_X_add_one_pow,
      Polynomial.coeff_one, hk.ne']
  have hsum_a : (∑ i, a i) = -1 := by
    have hc0 := hcoeff_lt 0 hnpos
    have hc0' : T.coeff 0 = 1 + ∑ i, a i := by
      dsimp [T, h]
      simp [Polynomial.coeff_X_add_one_pow]
    linarith
  have hdesc (k : ℕ) (hk : 0 < k) :
      (∑ i, a i * ((b i).descFactorial k : ℝ)) = (k.factorial : ℝ) * T.coeff k := by
    rw [hTcoeff k hk, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    ring
  have hstir (k x : ℕ) : (x : ℝ) ^ k =
      ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) *
        (x.descFactorial j : ℝ) := by
    norm_num [← Nat.cast_pow, Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
  have hpow (k : ℕ) (hk : 0 < k) :
      (∑ i, a i * (b i : ℝ) ^ k) =
        ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) *
          ((j.factorial : ℝ) * T.coeff j) := by
    calc
      (∑ i, a i * (b i : ℝ) ^ k) =
          ∑ i, a i * (∑ j ∈ Finset.range (k + 1),
            (Nat.stirlingSecond k j : ℝ) * ((b i).descFactorial j : ℝ)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hstir k (b i)]
      _ = ∑ i, ∑ j ∈ Finset.range (k + 1),
            a i * ((Nat.stirlingSecond k j : ℝ) * ((b i).descFactorial j : ℝ)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.range (k + 1), ∑ i,
            a i * ((Nat.stirlingSecond k j : ℝ) * ((b i).descFactorial j : ℝ)) := by
              rw [Finset.sum_comm]
      _ = ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) *
              (∑ i, a i * ((b i).descFactorial j : ℝ)) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) *
              ((j.factorial : ℝ) * T.coeff j) := by
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hj0 : j = 0
              · subst j
                obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk)
                simp [Nat.stirlingSecond_succ_zero]
              · rw [hdesc j (Nat.pos_of_ne_zero hj0)]
  have hpow_lt (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
      (∑ i, a i * (b i : ℝ) ^ k) = 0 := by
    rw [hpow k (by omega)]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [Nat.stirlingSecond_succ_zero]
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hjlt : j < n := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hkn
      rw [hcoeff_lt j hjlt]
      simp
  have hpow_n : (∑ i, a i * (b i : ℝ) ^ n) =
      (n.factorial : ℝ) * ((-1 : ℝ) ^ n * f.eval 1) := by
    rw [hpow n hnpos]
    rw [Finset.sum_eq_single n]
    · rw [Nat.stirlingSecond_self, hcoeff_n]
      ring
    · intro j hj hjn
      by_cases hj0 : j = 0
      · subst j
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [Nat.stirlingSecond_succ_zero]
      · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hjlt : j < n := by
          have hjle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          exact lt_of_le_of_ne hjle hjn
        rw [hcoeff_lt j hjlt]
        simp
    · intro hnmem
      simp at hnmem
  let Q : Polynomial ℝ := ∏ i, (X - C (b i : ℝ))
  have hQdeg : Q.natDegree = n := by
    dsimp [Q]
    have hdeg (i : Fin n) : (X - (b i : Polynomial ℝ)).natDegree = 1 := by
      simpa using (Polynomial.natDegree_X_sub_C (b i : ℝ))
    rw [Polynomial.natDegree_prod]
    · simp [hdeg]
    · intro i hi
      exact (Polynomial.monic_X_sub_C (b i : ℝ)).ne_zero
  have hQmonic : Q.Monic := by
    dsimp [Q]
    apply Polynomial.monic_prod_of_monic
    intro i hi
    exact Polynomial.monic_X_sub_C (b i : ℝ)
  have hQcoeff_n : Q.coeff n = 1 := by
    rw [← hQdeg]
    exact hQmonic.coeff_natDegree
  have hQcoeff_0 : Q.coeff 0 = (-1 : ℝ) ^ n * (∏ i, (b i : ℝ)) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp [Q]
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    rw [Finset.prod_neg]
    simp
  have hQroot (i : Fin n) : Q.eval (b i : ℝ) = 0 := by
    dsimp [Q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hzero : (∑ i, a i * Q.eval (b i : ℝ)) = 0 := by
    simp [hQroot]
  have hexpand : (∑ i, a i * Q.eval (b i : ℝ)) =
      ∑ k ∈ Finset.range (n+1), Q.coeff k * (∑ i, a i * (b i : ℝ)^k) := by
    calc
      (∑ i, a i * Q.eval (b i : ℝ)) =
          ∑ i, a i * (∑ k ∈ Finset.range (n+1), Q.coeff k * (b i : ℝ)^k) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Polynomial.eval_eq_sum_range']
            rw [hQdeg]
            omega
      _ = ∑ i, ∑ k ∈ Finset.range (n+1),
            a i * (Q.coeff k * (b i : ℝ)^k) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.range (n+1), ∑ i,
            a i * (Q.coeff k * (b i : ℝ)^k) := by
            rw [Finset.sum_comm]
      _ = ∑ k ∈ Finset.range (n+1), Q.coeff k * (∑ i, a i * (b i : ℝ)^k) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
  have hother : (∑ k ∈ (Finset.range (n+1)).erase n,
      Q.coeff k * (∑ i, a i * (b i : ℝ)^k)) =
      Q.coeff 0 * (∑ i, a i * (b i : ℝ)^0) := by
    apply Finset.sum_eq_single 0
    · intro k hk hk0
      have hkne : k ≠ n := (Finset.mem_erase.mp hk).1
      have hkle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
      have hklt : k < n := lt_of_le_of_ne hkle hkne
      rw [hpow_lt k (Nat.pos_of_ne_zero hk0) hklt]
      simp
    · intro h0mem
      have h0n : (0 : ℕ) ≠ n := by omega
      exact (h0mem (by simp [h0n])).elim
  have hmain : (0 : ℝ) = -((-1 : ℝ)^n * (∏ i, (b i : ℝ))) +
      (n.factorial : ℝ) * ((-1 : ℝ)^n * f.eval 1) := by
    rw [← hzero, hexpand]
    rw [← Finset.sum_erase_add _ _ (show n ∈ Finset.range (n+1) by simp)]
    rw [hother, hQcoeff_n, hpow_n, hQcoeff_0]
    simp [hsum_a]
  have hnfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hsq : ((-1 : ℝ)^n) * ((-1 : ℝ)^n) = 1 := by
    rw [← pow_add]
    simp
  have hfF : (n.factorial : ℝ) * f.eval 1 = ∏ i, (b i : ℝ) := by
    have hm := congrArg (fun z : ℝ => ((-1 : ℝ)^n) * z) hmain
    nlinarith
  rw [eq_div_iff hnfac]
  simpa [mul_comm] using hfF

end Putnam.Y1986.A6
