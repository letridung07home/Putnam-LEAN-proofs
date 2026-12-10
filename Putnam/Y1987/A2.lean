import Putnam.Common

/-!
# Putnam 1987 — A2

Statement:
  \item[A--2]
  The sequence of digits
  \[1 2 3 4 5 6 7 8 9 1 0 1 1 1 2 1 3 1 4 1 5 1 6 1 7 1 8 1 9 2 0 2 1 \dots\]
  is obtained by writing the positive integers in order.  If the $10^n$-th
  digit in this sequence occurs in the part of the sequence in which the
  $m$-digit numbers are placed, define $f(n)$ to be $m$.  For example, $f(2)=2$
  because the 100th digit enters the sequence in the placement of the two-digit
  integer 55.  Find, with proof, $f(1987)$.

Formalization: the integers with at most `m` digits (`9 * 10 ^ k` of them with
`k + 1` digits, for `k < m`) contribute exactly `digitsUpTo m` digits, and they
occupy positions `digitsUpTo (m-1) + 1, …, digitsUpTo m` of the sequence.
Hence `f n` is the least `m` with `10 ^ n ≤ digitsUpTo m`, and `f_eq_iff`
records that this is exactly the block of the `m`-digit integers.

Answer: `f 1987 = 1984`.  The proof uses the closed form
`9 * digitsUpTo m + 10 ^ m = 9 * m * 10 ^ m + 1`, i.e.
`digitsUpTo m = (10^m (9m - 1) + 1) / 9`: for `m = 1983` this is less than
`10^1987`, for `m = 1984` at least `10^1987`.

The `exponentiation.threshold` option is raised so that the statement
`10 ^ 1987` appearing below can be compared definitionally with `10 ^ (1983+4)`;
no proof step evaluates `10 ^ 1987`.
-/

open Finset

namespace Putnam.Y1987.A2

set_option exponentiation.threshold 4000

/-- The total number of digits used by all positive integers with at most `m`
digits: for each `k < m` there are `9 * 10 ^ k` integers with `k + 1` digits. -/
def digitsUpTo (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, 9 * 10 ^ k * (k + 1)

lemma digitsUpTo_succ (m : ℕ) :
    digitsUpTo (m + 1) = digitsUpTo m + 9 * 10 ^ m * (m + 1) := by
  simp [digitsUpTo, Finset.sum_range_succ]

/-- Closed form of the digit count:
`9 * digitsUpTo m + 10^m = 9 m 10^m + 1`, i.e.
`digitsUpTo m = (10^m (9m - 1) + 1) / 9`. -/
lemma digitsUpTo_closed (m : ℕ) :
    9 * digitsUpTo m + 10 ^ m = 9 * m * 10 ^ m + 1 := by
  induction m with
  | zero => simp [digitsUpTo]
  | succ m ih =>
    rw [digitsUpTo_succ]
    have h10 : (10 : ℕ) ^ (m + 1) = 10 ^ m * 10 := by rw [pow_succ]
    have e1 : 9 * (digitsUpTo m + 9 * 10 ^ m * (m + 1)) + 10 ^ (m + 1)
        = (9 * digitsUpTo m + 10 ^ m) + (81 * 10 ^ m * (m + 1) + 9 * 10 ^ m) := by
      rw [h10]; ring
    rw [e1, ih, h10]
    ring

lemma monotone_digitsUpTo : Monotone digitsUpTo := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    (fun x _ _ => by positivity)

lemma exists_digitsUpTo_ge (N : ℕ) : ∃ m, N ≤ digitsUpTo m := by
  refine ⟨N + 1, ?_⟩
  have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
  have hterm : 9 * 10 ^ N * (N + 1) ≤ digitsUpTo (N + 1) := by
    unfold digitsUpTo
    exact Finset.single_le_sum (f := fun k => 9 * 10 ^ k * (k + 1))
      (fun i _ => by positivity) hmem
  have hP : 0 < 10 ^ N := by positivity
  have h1 : N + 1 ≤ 10 ^ N * (N + 1) := Nat.le_mul_of_pos_left (N + 1) hP
  have h2 : 10 ^ N * (N + 1) ≤ 9 * 10 ^ N * (N + 1) := by
    calc 10 ^ N * (N + 1) ≤ 9 * (10 ^ N * (N + 1)) :=
          Nat.le_mul_of_pos_left (10 ^ N * (N + 1)) (by norm_num)
      _ = 9 * 10 ^ N * (N + 1) := by ring
  omega

/-- `f n` is the number of digits of the integer in which the `10^n`-th digit of
the sequence `1234567891011…` occurs.  Since the integers with at most `m`
digits supply the first `digitsUpTo m` digits of the sequence, this is the least
`m` with `10 ^ n ≤ digitsUpTo m`. -/
def f (n : ℕ) : ℕ := Nat.find (exists_digitsUpTo_ge (10 ^ n))

/-- The `m`-digit integers (`m ≥ 1`) occupy the digits in positions
`digitsUpTo (m-1) + 1, …, digitsUpTo m` of the sequence.  Hence `f n = m`
exactly when the `10^n`-th digit falls in that block. -/
lemma f_eq_iff (n m : ℕ) (hm : 1 ≤ m) :
    f n = m ↔ digitsUpTo (m - 1) < 10 ^ n ∧ 10 ^ n ≤ digitsUpTo m := by
  constructor
  · intro h
    have hspec : 10 ^ n ≤ digitsUpTo m := by
      rw [← h]; exact Nat.find_spec (exists_digitsUpTo_ge (10 ^ n))
    refine ⟨?_, hspec⟩
    by_contra hbad
    have hbad' : 10 ^ n ≤ digitsUpTo (m - 1) := Nat.le_of_not_lt hbad
    have hlt : m - 1 < f n := by rw [h]; omega
    exact Nat.find_min (p := fun k => 10 ^ n ≤ digitsUpTo k)
      (exists_digitsUpTo_ge (10 ^ n)) hlt hbad'
  · rintro ⟨h1, h2⟩
    refine (Nat.find_eq_iff (exists_digitsUpTo_ge (10 ^ n))).mpr ⟨h2, ?_⟩
    intro k hk hkbad
    have hle : k ≤ m - 1 := by omega
    have := monotone_digitsUpTo hle
    omega

/-- Sanity check against the example in the problem: `f 2 = 2`. -/
lemma f_two : f 2 = 2 := by
  have h9 : digitsUpTo 1 = 9 := by decide
  have h189 : digitsUpTo 2 = 189 := by decide
  refine (Nat.find_eq_iff (exists_digitsUpTo_ge (10 ^ 2))).mpr ⟨?_, ?_⟩
  · rw [h189]; norm_num
  · intro k hk hkbad
    have hle : k ≤ 1 := by omega
    have := monotone_digitsUpTo hle
    omega

/-- If `9m + 1 ≤ 90000` and `m ≥ 1`, then the integers with at most `m` digits
use fewer than `10^(m+4)` digits. -/
lemma digitsUpTo_lt_pow (m : ℕ) (hm1 : 1 ≤ m) (hm : 9 * m + 1 ≤ 90000) :
    digitsUpTo m < 10 ^ (m + 4) := by
  have hcl := digitsUpTo_closed m
  have hA : 1 < 10 ^ m := Nat.one_lt_pow (by omega) (by norm_num)
  have hm' : 9 * m ≤ 89999 := by omega
  have hmA : 9 * m * 10 ^ m ≤ 89999 * 10 ^ m := Nat.mul_le_mul_right _ hm'
  have h1 : 9 * 10 ^ (m + 4) = 90000 * 10 ^ m := by rw [pow_add]; ring
  have key : 9 * digitsUpTo m + 10 ^ m < 9 * 10 ^ (m + 4) := by
    rw [h1]
    omega
  omega

/-- If `9000 < 9m`, then the integers with at most `m` digits already use more
than `10^(m+3)` digits. -/
lemma pow_le_digitsUpTo (m : ℕ) (hm : 9000 < 9 * m) :
    10 ^ (m + 3) ≤ digitsUpTo m := by
  have hcl := digitsUpTo_closed m
  have hm' : 9001 ≤ 9 * m := by omega
  have hmA : 9001 * 10 ^ m ≤ 9 * m * 10 ^ m := Nat.mul_le_mul_right _ hm'
  have h1 : 9 * 10 ^ (m + 3) = 9000 * 10 ^ m := by rw [pow_add]; ring
  have key : 9 * 10 ^ (m + 3) ≤ 9 * digitsUpTo m := by
    rw [h1]
    omega
  exact Nat.le_of_mul_le_mul_left key (by norm_num)

/-- The first `digitsUpTo 1983` digits of the sequence do not reach the
`10^1987`-th digit. -/
lemma digitsUpTo_1983_lt : digitsUpTo 1983 < 10 ^ 1987 :=
  digitsUpTo_lt_pow 1983 (by norm_num) (by norm_num)

/-- The `1984`-digit integers reach the `10^1987`-th digit. -/
lemma digitsUpTo_1984_ge : 10 ^ 1987 ≤ digitsUpTo 1984 :=
  pow_le_digitsUpTo 1984 (by norm_num)

/-- **Putnam 1987 A2.**  The `10^1987`-th digit of `1234567891011…` occurs in
the placement of the `1984`-digit integers, i.e. `f 1987 = 1984`. -/
theorem putnam_1987_a2 : f 1987 = 1984 := by
  have hlt := digitsUpTo_1983_lt
  refine (Nat.find_eq_iff (exists_digitsUpTo_ge (10 ^ 1987))).mpr
    ⟨digitsUpTo_1984_ge, ?_⟩
  intro k hk hkbad
  have hle : k ≤ 1983 := by omega
  have := monotone_digitsUpTo hle
  omega

end Putnam.Y1987.A2
