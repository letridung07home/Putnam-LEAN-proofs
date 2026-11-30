import Putnam.Common

/-!
# Putnam 1986 — A2

Statement:
  \item[A--2]
  What is the units (i.e., rightmost) digit of
  \[
  \left\lfloor \frac{10^{20000}}{10^{100}+3}\right\rfloor ?
  \]
  %Here $\lfloor x \rfloor$ is the greatest integer less than or equal to
  %$x$.

The answer is $3$. Write $x = 10^{100}$ and $m = x+3$. Since
$x^2 - 9 = (x-3)(x+3)$, we have $x^2 \equiv 9 \pmod m$, hence
$x^{200} \equiv 9^{100} = 3^{200} \pmod m$. As $3^{200} = 9^{100} <
10^{100} < m$, the remainder of $10^{20000} = x^{200}$ on division by $m$
is exactly $3^{200}$, so
$$F m + 3^{200} = 10^{20000}, \qquad F = \lfloor 10^{20000}/m \rfloor.$$
Reducing modulo $10$ gives $3F + 1 \equiv 0$, i.e. $3F \equiv 9 = 3\cdot 3$.
Since $3$ is coprime to $10$, we cancel it and get $F \equiv 3 \pmod{10}$.
-/

namespace Putnam.Y1986.A2

/-- The remainder of `10^20000` modulo `10^100 + 3` is `3^200`. -/
lemma putnam_1986_a2_aux1 : 10 ^ 20000 % (10 ^ 100 + 3) = 3 ^ 200 := by
  set x : ℕ := 10 ^ 100 with hxdef
  set m : ℕ := x + 3 with hmdef
  have hx3 : 3 ≤ x := by
    rw [hxdef]
    norm_num
  have hxd : x - 3 + 3 = x := Nat.sub_add_cancel hx3
  have hxsq : x ^ 2 = 9 + (x - 3) * m := by
    rw [hmdef]
    nlinarith
  have hx2mod : x ^ 2 ≡ 9 [MOD m] := by
    change x ^ 2 % m = 9 % m
    rw [hxsq]
    simp [Nat.add_mod, Nat.mul_mod_left]
  have hpow : (x ^ 2) ^ 100 ≡ 9 ^ 100 [MOD m] := Nat.ModEq.pow 100 hx2mod
  have hpow' : x ^ 200 ≡ 9 ^ 100 [MOD m] := by
    simpa [← pow_mul] using hpow
  have h9 : 9 ^ 100 = 3 ^ 200 := by
    norm_num
  have hlt9 : 9 ^ 100 < x := by
    rw [hxdef]
    exact Nat.pow_lt_pow_left (by norm_num) (by norm_num)
  have hlt : 9 ^ 100 < m := by
    rw [hmdef]
    exact lt_of_lt_of_le hlt9 (Nat.le_add_right x 3)
  have hrem := hpow'
  change x ^ 200 % m = 9 ^ 100 % m at hrem
  rw [Nat.mod_eq_of_lt hlt] at hrem
  have hxm : (10 ^ 100) ^ 200 = 10 ^ 20000 := by
    rw [← pow_mul]
  rw [hxdef, hmdef, hxm] at hrem
  rw [← h9]
  exact hrem

theorem putnam_1986_a2 : (10 ^ 20000 / (10 ^ 100 + 3)) % 10 = 3 := by
  set m : ℕ := 10 ^ 100 + 3 with hmdef
  set F : ℕ := 10 ^ 20000 / m with hFdef
  have hmain : F * m + 3 ^ 200 = 10 ^ 20000 := by
    have h := Nat.div_add_mod (10 ^ 20000) m
    rw [putnam_1986_a2_aux1] at h
    rw [hFdef, Nat.mul_comm (10 ^ 20000 / m) m]
    exact h
  have hm : m ≡ 3 [MOD 10] := by
    change m % 10 = 3 % 10
    rw [hmdef, Nat.add_mod, Nat.pow_mod]
  have hnum : 10 ^ 20000 ≡ 0 [MOD 10] := by
    change 10 ^ 20000 % 10 = 0 % 10
    rw [Nat.pow_mod]
    norm_num
  have h3p : 3 ^ 200 ≡ 1 [MOD 10] := by
    norm_num
  have hFm : F * m ≡ F * 3 [MOD 10] := Nat.ModEq.mul_left F hm
  have htot : F * m + 3 ^ 200 ≡ 0 [MOD 10] := by
    change (F * m + 3 ^ 200) % 10 = 0 % 10
    change 10 ^ 20000 % 10 = 0 % 10 at hnum
    rw [hmain]
    exact hnum
  have hsum : F * 3 + 1 ≡ 0 [MOD 10] := (hFm.add h3p).symm.trans htot
  have hr : (F * 3) % 10 = 9 := by
    change (F * 3 + 1) % 10 = 0 % 10 at hsum
    rw [Nat.add_mod] at hsum
    norm_num at hsum
    have hlt : (F * 3) % 10 < 10 := Nat.mod_lt _ (by norm_num)
    omega
  have hF3 : F * 3 ≡ 3 * 3 [MOD 10] := by
    change (F * 3) % 10 = (3 * 3) % 10
    rw [hr]
  have hcancel := Nat.ModEq.cancel_right_div_gcd (by norm_num : 0 < 10) hF3
  norm_num at hcancel
  change F % 10 = 3
  change F % 10 = 3 % 10 at hcancel
  simpa using hcancel

end Putnam.Y1986.A2
