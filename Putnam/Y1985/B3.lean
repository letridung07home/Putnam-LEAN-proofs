import Putnam.Common

/-!
# Putnam 1985 — B3

Statement:
  \item[B--3]
  Let
  \[
  \begin{array}{cccc} a_{1,1} & a_{1,2} & a_{1,3} & \dots \\
  a_{2,1} & a_{2,2} & a_{2,3} & \dots \\
  a_{3,1} & a_{3,2} & a_{3,3} & \dots \\
  \vdots & \vdots & \vdots & \ddots
  \end{array}
  \]
  be a doubly infinite array of positive integers, and suppose each
  positive integer appears exactly eight times in the array. Prove that
  $a_{m,n} > mn$ for some pair of positive integers $(m,n)$.


Suppose instead that $a_{m,n} \le mn$ everywhere. Take $k = 2^{17}$ and let
$S = \{(m,n) : 1 \le m, 1 \le n, mn \le k\}$. Every entry in $S$ is at most
$k$, so the pairs of $S$ are among the positions of the values $1,\dots,k$;
each value occurs eight times, giving $|S| \le 8k$. But $S$ contains the
dyadic rectangle union

  $2^j \le m < 2^{j+1},\ 1 \le n \le 2^{16-j}$  for $j = 0,\dots,16$,

which has $17 \cdot 2^{16}$ elements. Since $17 \cdot 2^{16} > 8 \cdot 2^{17}$,
this is a contradiction. The array is modelled as `a : ℕ → ℕ → ℕ` with only
positive indices significant; "appears exactly eight times" is formalised by
supplying, for each positive value, a finset of exactly eight positions.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
-- The counting proof creates large proof terms; this linter times out on them.
set_option linter.constructorNameAsVariable false

namespace Putnam.Y1985.B3

/-- Pairs `(m,n)` with `m,n ≥ 1` and `m*n ≤ k`. -/
def putnam_1985_b3_S (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 k).product (Finset.Icc 1 k)).filter (fun p => p.1 * p.2 ≤ k)

/-- The dyadic test set: for `j = 0..16`, `m` runs over `[2^j, 2^(j+1))` and
    `n` over `[1, 2^(16-j)]`. Every such pair has `m*n < 2^17`. -/
def putnam_1985_b3_T : Finset (ℕ × ℕ) := (Finset.range 17).biUnion (fun j =>
  (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).product (Finset.Icc 1 (2 ^ (16 - j))))

lemma putnam_1985_b3_T_card : putnam_1985_b3_T.card = 17 * 2 ^ 16 := by
  dsimp [putnam_1985_b3_T]
  rw [Finset.card_biUnion]
  · have hblock : ∀ j ∈ Finset.range 17,
        ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).product
          (Finset.Icc 1 (2 ^ (16 - j)))).card = 2 ^ 16 := by
      intro j hj
      have hj16 : j ≤ 16 := by
        have hjlt : j < 17 := by simpa using hj
        omega
      have hcard1 : (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).card = 2 ^ j := by
        rw [Nat.card_Icc, Nat.pow_succ]
        have hp : 0 < 2 ^ j := pow_pos (by norm_num) j
        omega
      have hcard2 : (Finset.Icc 1 (2 ^ (16 - j))).card = 2 ^ (16 - j) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc
        ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).product
          (Finset.Icc 1 (2 ^ (16 - j)))).card =
            (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).card *
              (Finset.Icc 1 (2 ^ (16 - j))).card := Finset.card_product _ _
        _ = 2 ^ 16 := by
          rw [hcard1, hcard2, ← pow_add]
          congr 1
          omega
    calc
      (∑ j ∈ Finset.range 17,
        ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).product
          (Finset.Icc 1 (2 ^ (16 - j)))).card) =
          ∑ j ∈ Finset.range 17, 2 ^ 16 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hblock j hj
      _ = 17 * 2 ^ 16 := by simp
  · intro j hj i hi hji
    have hj16 : j ≤ 16 := by
      have hjlt : j < 17 := by simpa using hj
      omega
    have hi16 : i ≤ 16 := by
      have hilt : i < 17 := by simpa using hi
      omega
    change Disjoint
      ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).product (Finset.Icc 1 (2 ^ (16 - j))))
      ((Finset.Icc (2 ^ i) (2 ^ (i + 1) - 1)).product (Finset.Icc 1 (2 ^ (16 - i))))
    rw [Finset.disjoint_left]
    intro p hpj hpi
    have hmJ := Finset.mem_Icc.mp (Finset.mem_product.mp hpj).1
    have hmI := Finset.mem_Icc.mp (Finset.mem_product.mp hpi).1
    by_cases hlt : j < i
    · have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hltpow : p.1 < 2 ^ (j + 1) := by
        have : 0 < 2 ^ (j + 1) := pow_pos (by norm_num) (j + 1)
        omega
      omega
    · have hgt : i < j := by omega
      have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hltpow : p.1 < 2 ^ (i + 1) := by
        have : 0 < 2 ^ (i + 1) := pow_pos (by norm_num) (i + 1)
        omega
      omega

lemma putnam_1985_b3_T_subset_S {k : ℕ} (hk : 2 ^ 17 ≤ k) :
    putnam_1985_b3_T ⊆ putnam_1985_b3_S k := by
  intro p hp
  rw [putnam_1985_b3_T, Finset.mem_biUnion] at hp
  rcases hp with ⟨j, hj, hpj⟩
  have hj16 : j ≤ 16 := by
    have hjlt : j < 17 := by simpa using hj
    omega
  have hpj' := Finset.mem_product.mp hpj
  have hmIcc := Finset.mem_Icc.mp hpj'.1
  have hnIcc := Finset.mem_Icc.mp hpj'.2
  have hmpos : 0 < p.1 := by
    have : 0 < 2 ^ j := pow_pos (by norm_num) j
    omega
  have hnpos : 0 < p.2 := hnIcc.1
  have hmlek : p.1 ≤ k := by
    have hmono : 2 ^ (j + 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hnlek : p.2 ≤ k := by
    have hmono : 2 ^ (16 - j) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hprod : p.1 * p.2 ≤ k := by
    have hmul₁ : p.1 * p.2 ≤ (2 ^ (j + 1) - 1) * 2 ^ (16 - j) :=
      Nat.mul_le_mul hmIcc.2 hnIcc.2
    have hmul₂ : (2 ^ (j + 1) - 1) * 2 ^ (16 - j) ≤ 2 ^ 17 := by
      calc
        (2 ^ (j + 1) - 1) * 2 ^ (16 - j) ≤ 2 ^ (j + 1) * 2 ^ (16 - j) :=
          Nat.mul_le_mul_right (2 ^ (16 - j)) (Nat.sub_le _ _)
        _ = 2 ^ ((j + 1) + (16 - j)) := by rw [← pow_add]
        _ = 2 ^ 17 := by congr; omega
    omega
  rw [putnam_1985_b3_S, Finset.mem_filter]
  exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hmpos, hmlek⟩,
    Finset.mem_Icc.mpr ⟨hnpos, hnlek⟩⟩, hprod⟩

/-- Under `a m n ≤ m*n`, every pair in `S k` has its entry among `1..k`. Since
    each such value occurs eight times, `(S k).card ≤ 8*k`. -/
lemma putnam_1985_b3_upper (a : ℕ → ℕ → ℕ)
    (hpos : ∀ m n : ℕ, 0 < m → 0 < n → 0 < a m n)
    (hcnt : ∀ v : ℕ, 0 < v → ∃ s : Finset (ℕ × ℕ), s.card = 8 ∧
      ∀ p : ℕ × ℕ, p ∈ s ↔ 0 < p.1 ∧ 0 < p.2 ∧ a p.1 p.2 = v)
    (hsmall : ∀ m n : ℕ, 0 < m → 0 < n → a m n ≤ m * n) (k : ℕ) :
    (putnam_1985_b3_S k).card ≤ 8 * k := by
  classical
  let occ : ℕ → Finset (ℕ × ℕ) := fun v =>
    if hv : 0 < v then Classical.choose (hcnt v hv) else ∅
  have occ_card : ∀ v, 0 < v → (occ v).card = 8 := by
    intro v hv
    dsimp [occ]
    simpa [hv] using (Classical.choose_spec (hcnt v hv)).1
  have occ_mem : ∀ v p, 0 < v → (p ∈ occ v ↔ 0 < p.1 ∧ 0 < p.2 ∧ a p.1 p.2 = v) := by
    intro v p hv
    dsimp [occ]
    simpa [hv] using (Classical.choose_spec (hcnt v hv)).2 p
  let U : Finset (ℕ × ℕ) := (Finset.Icc 1 k).biUnion occ
  have hdisj : (↑(Finset.Icc 1 k) : Set ℕ).PairwiseDisjoint occ := by
    intro v hv w hw hvw
    change Disjoint (occ v) (occ w)
    rw [Finset.disjoint_left]
    intro p hpv hpw
    have hvpos : 0 < v := (Finset.mem_Icc.mp hv).1
    have hwpos : 0 < w := (Finset.mem_Icc.mp hw).1
    have hvEq : a p.1 p.2 = v := (occ_mem v p hvpos).1 hpv |>.2.2
    have hwEq : a p.1 p.2 = w := (occ_mem w p hwpos).1 hpw |>.2.2
    exact hvw (hvEq.symm.trans hwEq)
  have hUcard : U.card = 8 * k := by
    dsimp [U]
    rw [Finset.card_biUnion hdisj]
    calc
      (∑ v ∈ Finset.Icc 1 k, (occ v).card) = ∑ v ∈ Finset.Icc 1 k, 8 := by
        apply Finset.sum_congr rfl
        intro v hv
        exact occ_card v (Finset.mem_Icc.mp hv).1
      _ = (Finset.Icc 1 k).card * 8 := by simp
      _ = k * 8 := by rw [Nat.card_Icc]; omega
      _ = 8 * k := by omega
  have hSU : putnam_1985_b3_S k ⊆ U := by
    intro p hp
    rw [putnam_1985_b3_S] at hp
    have hp' := Finset.mem_filter.mp hp
    have hpIn := Finset.mem_product.mp hp'.1
    have hmIcc := Finset.mem_Icc.mp hpIn.1
    have hnIcc := Finset.mem_Icc.mp hpIn.2
    have hmpos : 0 < p.1 := hmIcc.1
    have hnpos : 0 < p.2 := hnIcc.1
    have hvpos : 0 < a p.1 p.2 := hpos p.1 p.2 hmpos hnpos
    have hvle : a p.1 p.2 ≤ k := le_trans (hsmall p.1 p.2 hmpos hnpos) hp'.2
    have hvIcc : a p.1 p.2 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hvpos, hvle⟩
    rw [Finset.mem_biUnion]
    exact ⟨a p.1 p.2, hvIcc, (occ_mem (a p.1 p.2) p hvpos).2 ⟨hmpos, hnpos, rfl⟩⟩
  exact le_trans (Finset.card_le_card hSU) (le_of_eq hUcard)

theorem putnam_1985_b3 (a : ℕ → ℕ → ℕ)
    (hpos : ∀ m n : ℕ, 0 < m → 0 < n → 0 < a m n)
    (hcnt : ∀ v : ℕ, 0 < v → ∃ s : Finset (ℕ × ℕ), s.card = 8 ∧
      ∀ p : ℕ × ℕ, p ∈ s ↔ 0 < p.1 ∧ 0 < p.2 ∧ a p.1 p.2 = v) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m * n < a m n := by
  classical
  by_contra hgoal
  push Not at hgoal
  let k := 2 ^ 17
  have hupper := putnam_1985_b3_upper a hpos hcnt hgoal k
  have hlower : 8 * k < (putnam_1985_b3_S k).card := by
    calc
      8 * k < 17 * 2 ^ 16 := by norm_num [k]
      _ = putnam_1985_b3_T.card := putnam_1985_b3_T_card.symm
      _ ≤ (putnam_1985_b3_S k).card := by
        apply Finset.card_le_card
        exact putnam_1985_b3_T_subset_S (by norm_num [k])
  exact (not_lt_of_ge hupper) hlower

end Putnam.Y1985.B3
