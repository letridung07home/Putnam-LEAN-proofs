import Putnam.Common

/-!
# Putnam 1985 — A4

Statement:
  \item[A--4]
  Define a sequence $\{a_i\}$ by $a_1=3$ and $a_{i+1}=3^{a_i}$ for
  $i\geq 1$. Which integers between 00 and 99 inclusive occur as the
  last two digits in the decimal expansion of infinitely many $a_i$?

The answer is $87$ (and only $87$). Since $\operatorname{ord}_4(3)=2$,
$\operatorname{ord}_{20}(3)=4$ and $\operatorname{ord}_{100}(3)=20$, the
tail of the sequence is constant modulo $100$: for every $i \ge 3$,
$a_i \equiv 3^7 \equiv 87 \pmod{100}$. Only $a_1 = 3$ and $a_2 = 27$ can
give any other residue, and each occurs just once.

The Lean sequence is $0$-indexed, with `seq n` representing $a_{n+1}$.
-/

namespace Putnam.Y1985.A4

/-- The sequence $a_1 = 3$, $a_{i+1} = 3^{a_i}$, reindexed from $0$:
    `seq n` is $a_{n+1}$. -/
def putnam_1985_a4_seq : ℕ → ℕ
  | 0 => 3
  | n + 1 => 3 ^ putnam_1985_a4_seq n

/-- Every term is congruent to $3$ modulo $4$. Indeed $3^2 = 9 \equiv 1
    \pmod 4$, and induction gives `seq n % 4 = 3`, hence `seq n` is odd and
    `3 ^ seq n = 9 ^ (seq n / 2) * 3 ≡ 3 (mod 4)`. -/
lemma putnam_1985_a4_seq_mod4 (n : ℕ) : putnam_1985_a4_seq n % 4 = 3 := by
  induction n with
  | zero => norm_num [putnam_1985_a4_seq]
  | succ n ih =>
      rw [putnam_1985_a4_seq]
      have hodd : putnam_1985_a4_seq n % 2 = 1 := by omega
      have hdecomp : putnam_1985_a4_seq n = 2 * (putnam_1985_a4_seq n / 2) + 1 := by
        have h := Nat.div_add_mod (putnam_1985_a4_seq n) 2
        omega
      rw [hdecomp, pow_add, pow_mul]
      norm_num
      have h9 : (9 : ℕ) ≡ 1 [MOD 4] := by norm_num [Nat.ModEq]
      have h9pow := Nat.ModEq.pow (putnam_1985_a4_seq n / 2) h9
      have hm := Nat.ModEq.mul h9pow (Nat.ModEq.refl (n := 4) 3)
      norm_num at hm ⊢
      exact hm

/-- For $n \ge 1$ (i.e. $a_i$ with $i \ge 2$), `seq n ≡ 7 (mod 20)`:
    writing `seq (n-1) = 4k+3` gives
    `3 ^ (4k+3) = 81^k * 27 ≡ 1^k * 27 ≡ 7 (mod 20)`. -/
lemma putnam_1985_a4_seq_mod20 (n : ℕ) (hn : 1 ≤ n) :
    putnam_1985_a4_seq n % 20 = 7 := by
  cases n with
  | zero => omega
  | succ m =>
      rw [putnam_1985_a4_seq]
      have h4 : putnam_1985_a4_seq m % 4 = 3 := putnam_1985_a4_seq_mod4 m
      have hdecomp : putnam_1985_a4_seq m = 4 * (putnam_1985_a4_seq m / 4) + 3 := by
        have h := Nat.div_add_mod (putnam_1985_a4_seq m) 4
        omega
      rw [hdecomp, pow_add, pow_mul]
      norm_num
      have h81 : (81 : ℕ) ≡ 1 [MOD 20] := by norm_num [Nat.ModEq]
      have h81pow := Nat.ModEq.pow (putnam_1985_a4_seq m / 4) h81
      have hm := Nat.ModEq.mul h81pow (Nat.ModEq.refl (n := 20) 27)
      norm_num at hm ⊢
      exact hm

/-- For $n \ge 2$ (i.e. $a_i$ with $i \ge 3$), `seq n ≡ 87 (mod 100)`:
    writing `seq (n-1) = 20k+7` gives
    `3 ^ (20k+7) = (3^20)^k * 3^7 ≡ 1^k * 2187 ≡ 87 (mod 100)`. -/
lemma putnam_1985_a4_seq_mod100 (n : ℕ) (hn : 2 ≤ n) :
    putnam_1985_a4_seq n % 100 = 87 := by
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero => omega
      | succ m =>
          rw [putnam_1985_a4_seq]
          have h20 : putnam_1985_a4_seq (m + 1) % 20 = 7 :=
            putnam_1985_a4_seq_mod20 (m + 1) (by omega)
          have hdecomp :
              putnam_1985_a4_seq (m + 1) = 20 * (putnam_1985_a4_seq (m + 1) / 20) + 7 := by
            have h := Nat.div_add_mod (putnam_1985_a4_seq (m + 1)) 20
            omega
          rw [hdecomp, pow_add, pow_mul]
          norm_num
          have h3pow : (3 ^ 20 : ℕ) ≡ 1 [MOD 100] := by norm_num [Nat.ModEq]
          have hp := Nat.ModEq.pow (putnam_1985_a4_seq (m + 1) / 20) h3pow
          have hm := Nat.ModEq.mul hp (Nat.ModEq.refl (n := 100) (3 ^ 7))
          norm_num at hm ⊢
          exact hm

/-- `d` among the last two digits occurs infinitely often if the set of
    indices with `seq n % 100 = d` is infinite. -/
def putnam_1985_a4_occursInfinitely (d : ℕ) : Prop :=
  ({n : ℕ | putnam_1985_a4_seq n % 100 = d}).Infinite

/-- Among the integers $0 \le d \le 99$, exactly $d = 87$ occurs as the
    last two digits of infinitely many terms of the sequence. -/
theorem putnam_1985_a4 (d : ℕ) (hd : d < 100) :
    putnam_1985_a4_occursInfinitely d ↔ d = 87 := by
  constructor
  · intro hinf
    by_contra hne
    have hsub : {n : ℕ | putnam_1985_a4_seq n % 100 = d} ⊆ ({0, 1} : Set ℕ) := by
      intro n hn
      change putnam_1985_a4_seq n % 100 = d at hn
      by_cases h2 : 2 ≤ n
      · have h87 := putnam_1985_a4_seq_mod100 n h2
        rw [h87] at hn
        omega
      · simp
        omega
    have hfin : ({n : ℕ | putnam_1985_a4_seq n % 100 = d}).Finite := by
      apply Set.Finite.subset ?_ hsub
      simp
    exact hinf hfin
  · intro heq
    subst d
    unfold putnam_1985_a4_occursInfinitely
    apply Set.Infinite.mono ?_ (Set.Ici_infinite (2 : ℕ))
    intro n hn
    exact putnam_1985_a4_seq_mod100 n hn

end Putnam.Y1985.A4
