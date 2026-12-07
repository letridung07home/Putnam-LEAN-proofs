import Putnam.Common

/-!
# Putnam 1986 — B3

Statement:
  \item[B--3]
  Let $\Gamma$ consist of all polynomials in $x$ with integer coefficients.
  For $f$ and $g$ in $\Gamma$ and $m$ a positive integer, let
  $f \equiv g \pmod{m}$ mean that every coefficient of $f-g$ is an integral
  multiple of $m$. Let $n$ and $p$ be positive integers with $p$ prime.
  Given that $f,g,h,r$ and $s$ are in $\Gamma$ with
  $rf+sg\equiv 1 \pmod{p}$ and $fg \equiv h \pmod{p}$, prove that there exist
  $F$ and $G$ in $\Gamma$ with $F \equiv f \pmod{p}$, $G \equiv g \pmod{p}$,
  and $FG \equiv h \pmod{p^n}$.

This is Hensel lifting in `ℤ[X]`.  "Every coefficient of `P` is a multiple of
`m`" is the same as `C m ∣ P` in `ℤ[X]` (`putnam_1986_b3_aux1`), so the
hypotheses say that `f` is invertible mod the ideal `(p, g)`.  One lifting step
(`putnam_1986_b3_aux2`): if `h - F*G = p^k * E` with `k ≥ 1` while
`r*F + s*G ≡ 1 (mod p)`, set `F' = F + p^k*s*E` and `G' = G + p^k*r*E`.  Then
`F' ≡ F` and `G' ≡ G` mod `p`, and

  `h - F'*G' = p^k * E * (1 - (r*F + s*G)) - p^(2k) * (r*s*E^2)`,

which is divisible by `p^(k+1)`: the first summand because `p ∣ 1 - (r*F + s*G)`
and the second because `k ≥ 1`.  Iterating `n` times
(`putnam_1986_b3_aux3`) keeps both `F ≡ f` and `G ≡ g` mod `p` (each further
correction is a multiple of `p`) and makes the product congruent to `h` mod
`p^n`.
-/

namespace Putnam.Y1986.B3

open Polynomial

/-- Coefficientwise congruence modulo `m` in `ℤ[X]`: every coefficient of
`f - g` is an integral multiple of `m`. -/
def CongrMod (m : ℕ) (f g : ℤ[X]) : Prop := ∀ i, (m : ℤ) ∣ (f - g).coeff i

/-- Coefficientwise congruence modulo `m` is the same as divisibility of the
difference by the constant polynomial `m`. -/
lemma putnam_1986_b3_aux1 (m : ℕ) (f g : ℤ[X]) :
    CongrMod m f g ↔ C (m : ℤ) ∣ (f - g) :=
  (C_dvd_iff_dvd_coeff (m : ℤ) (f - g)).symm

/-- One Hensel step: if `h - F*G` is divisible by `q^k` with `k ≥ 1`, and
`r*F + s*G ≡ 1` mod `q`, then `(F, G)` can be corrected within its congruence
class mod `q` so that `h - F*G` becomes divisible by `q^(k+1)`. -/
lemma putnam_1986_b3_aux2 (R : Type*) [CommRing R] (q : R) (k : ℕ) (hk : 1 ≤ k)
    (F G h E r s : R) (hE : h - F * G = q ^ k * E) (hRF : q ∣ (r * F + s * G - 1)) :
    ∃ F' G' : R, q ∣ (F' - F) ∧ q ∣ (G' - G) ∧ q ^ (k + 1) ∣ (h - F' * G') := by
  have hqk : q ∣ q ^ k := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact ⟨q ^ k', by rw [pow_succ']⟩
  refine ⟨F + q ^ k * (s * E), G + q ^ k * (r * E), ?_, ?_, ?_⟩
  · rw [show F + q ^ k * (s * E) - F = q ^ k * (s * E) by ring]
    exact dvd_mul_of_dvd_left hqk _
  · rw [show G + q ^ k * (r * E) - G = q ^ k * (r * E) by ring]
    exact dvd_mul_of_dvd_left hqk _
  · have hkey : h - (F + q ^ k * (s * E)) * (G + q ^ k * (r * E))
        = (h - F * G) - q ^ k * E * (r * F + s * G) - q ^ k * q ^ k * (r * s * E ^ 2) := by
      ring
    rw [hkey, hE]
    have h1 : q ∣ (1 - (r * F + s * G)) := by
      rw [show (1 : R) - (r * F + s * G) = -(r * F + s * G - 1) by ring]
      exact dvd_neg.mpr hRF
    have hA : q ^ (k + 1) ∣ q ^ k * (E * (1 - (r * F + s * G))) := by
      rw [pow_succ]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h1 E)
    have hB : q ^ (k + 1) ∣ q ^ k * q ^ k * (r * s * E ^ 2) := by
      have hB1 : q ^ (k + 1) ∣ q ^ k * q ^ k := by
        rw [pow_succ]
        exact mul_dvd_mul_left _ hqk
      exact dvd_mul_of_dvd_left hB1 _
    have hsplit :
        q ^ k * E - q ^ k * E * (r * F + s * G) - q ^ k * q ^ k * (r * s * E ^ 2)
          = q ^ k * (E * (1 - (r * F + s * G))) - q ^ k * q ^ k * (r * s * E ^ 2) := by
      ring
    rw [hsplit]
    exact dvd_sub hA hB

/-- Hensel lifting: if `r*f + s*g ≡ 1` and `f*g ≡ h` mod `q`, then `f` and `g`
can be perturbed by multiples of `q` so that their product is `≡ h` mod `q^n`. -/
lemma putnam_1986_b3_aux3 (R : Type*) [CommRing R] (q f g h r s : R) (n : ℕ)
    (hcop : q ∣ (r * f + s * g - 1)) (hfg : q ∣ (f * g - h)) :
    ∃ F G : R, q ∣ (F - f) ∧ q ∣ (G - g) ∧ q ^ n ∣ (h - F * G) := by
  have key : ∀ k : ℕ, ∃ F G : R, q ∣ (F - f) ∧ q ∣ (G - g) ∧
      q ^ k ∣ (h - F * G) ∧ q ∣ (r * F + s * G - 1) := by
    intro k
    induction k with
    | zero => exact ⟨f, g, by simp, by simp, by simp, by simpa using hcop⟩
    | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · refine ⟨f, g, by simp, by simp, ?_, hcop⟩
          rw [pow_one, show h - f * g = -(f * g - h) by ring]
          exact dvd_neg.mpr hfg
        · obtain ⟨F, G, hF, hG, hpow, hinv⟩ := ih
          obtain ⟨E, hE⟩ := hpow
          obtain ⟨F', G', hF', hG', hFG⟩ := putnam_1986_b3_aux2 R q k hk F G h E r s hE hinv
          refine ⟨F', G', ?_, ?_, hFG, ?_⟩
          · rw [show F' - f = (F' - F) + (F - f) by ring]
            exact dvd_add hF' hF
          · rw [show G' - g = (G' - G) + (G - g) by ring]
            exact dvd_add hG' hG
          · rw [show r * F' + s * G' - 1
                = (r * F + s * G - 1) + r * (F' - F) + s * (G' - G) by ring]
            exact dvd_add (dvd_add hinv (dvd_mul_of_dvd_right hF' r)) (dvd_mul_of_dvd_right hG' s)
  obtain ⟨F, G, hF, hG, hpow, -⟩ := key n
  exact ⟨F, G, hF, hG, hpow⟩

/-- **Putnam 1986 B3.** For `Γ = ℤ[x]`, if `p` is prime, `rf + sg ≡ 1 (mod p)`
and `fg ≡ h (mod p)`, then there are `F ≡ f` and `G ≡ g` mod `p` with
`FG ≡ h (mod p^n)`. -/
theorem putnam_1986_b3 (n p : ℕ) (_hn : 0 < n) (_hp : p.Prime) (f g h r s : ℤ[X])
    (hcop : CongrMod p (r * f + s * g) 1) (hfg : CongrMod p (f * g) h) :
    ∃ F G : ℤ[X], CongrMod p F f ∧ CongrMod p G g ∧ CongrMod (p ^ n) (F * G) h := by
  obtain ⟨F, G, hF, hG, hFG⟩ :=
    putnam_1986_b3_aux3 (ℤ[X]) (C (p : ℤ)) f g h r s n
      ((putnam_1986_b3_aux1 p _ _).mp hcop) ((putnam_1986_b3_aux1 p _ _).mp hfg)
  refine ⟨F, G, (putnam_1986_b3_aux1 p F f).mpr hF,
    (putnam_1986_b3_aux1 p G g).mpr hG, ?_⟩
  rw [putnam_1986_b3_aux1, Nat.cast_pow, C_pow]
  rw [show F * G - h = -(h - F * G) by ring]
  exact dvd_neg.mpr hFG

end Putnam.Y1986.B3
