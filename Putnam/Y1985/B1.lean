import Putnam.Common

/-!
# Putnam 1985 — B1

Statement:
  \item[B--1]
  Let $k$ be the smallest positive integer for which there exist
  distinct integers $m_1, m_2, m_3, m_4, m_5$ such that the polynomial
  \[
  p(x) = (x-m_1)(x-m_2)(x-m_3)(x-m_4)(x-m_5)
  \]
  has exactly $k$ nonzero coefficients. Find, with proof, a set of
  integers $m_1, m_2, m_3, m_4, m_5$ for which this minimum $k$ is achieved.


The answer is $k = 3$, achieved by $\{-2,-1,0,1,2\}$, since
$x(x^2-1)(x^2-4) = x^5 - 5x^3 + 4x$.

The nonzero coefficients are counted by `Polynomial.support.card`. The five
roots are indexed by `Fin 5` and required to be pairwise distinct.
-/

namespace Putnam.Y1985.B1

/-- p(x) = ∏ (x - m i). -/
noncomputable def putnam_1985_b1_poly (m : Fin 5 → ℤ) : Polynomial ℤ :=
  ∏ i : Fin 5, (Polynomial.X - Polynomial.C (m i))

lemma putnam_1985_b1_poly_monic (m : Fin 5 → ℤ) : (putnam_1985_b1_poly m).Monic := by
  unfold putnam_1985_b1_poly
  exact Polynomial.monic_prod_of_monic Finset.univ _ (by
    intro i hi
    exact Polynomial.monic_X_sub_C _)

lemma putnam_1985_b1_poly_natDegree (m : Fin 5 → ℤ) : (putnam_1985_b1_poly m).natDegree = 5 := by
  unfold putnam_1985_b1_poly
  rw [Polynomial.natDegree_prod]
  · calc
      ∑ i : Fin 5, (Polynomial.X - Polynomial.C (m i)).natDegree = ∑ i : Fin 5, 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Polynomial.natDegree_X_sub_C (m i)
      _ = 5 := by simp
  · intro i hi
    exact (Polynomial.monic_X_sub_C (m i)).ne_zero

lemma putnam_1985_b1_coeff_five (m : Fin 5 → ℤ) : (putnam_1985_b1_poly m).coeff 5 = 1 := by
  rw [← putnam_1985_b1_poly_natDegree m]
  exact (putnam_1985_b1_poly_monic m).coeff_natDegree

lemma putnam_1985_b1_poly_eval_root (m : Fin 5 → ℤ) (i : Fin 5) : (putnam_1985_b1_poly m).eval (m i) = 0 := by
  unfold putnam_1985_b1_poly
  change (Polynomial.evalRingHom (m i)) (∏ j : Fin 5, (Polynomial.X - Polynomial.C (m j))) = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

lemma putnam_1985_b1_coeff_eq_zero_of_not_mem (p : Polynomial ℤ) {n : ℕ} (h : n ∉ p.support) :
    p.coeff n = 0 := by
  simpa [Polynomial.mem_support_iff] using h

lemma putnam_1985_b1_poly_eq_X5_add (m : Fin 5 → ℤ) {j : ℕ} (hj5 : j ≠ 5)
    (hsub : (putnam_1985_b1_poly m).support ⊆ ({5, j} : Finset ℕ)) :
    putnam_1985_b1_poly m = Polynomial.X ^ 5 + Polynomial.C ((putnam_1985_b1_poly m).coeff j) * Polynomial.X ^ j := by
  have h5j : 5 ≠ j := Ne.symm hj5
  ext k
  by_cases hk5 : k = 5
  · subst k
    simp [putnam_1985_b1_coeff_five, Polynomial.coeff_X_pow, h5j]
  · by_cases hkj : k = j
    · subst k
      simp [Polynomial.coeff_X_pow, hj5]
    · have hknot : k ∉ (putnam_1985_b1_poly m).support := by
        intro hk
        have hk' := hsub hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
        omega
      have hcoeff : (putnam_1985_b1_poly m).coeff k = 0 := putnam_1985_b1_coeff_eq_zero_of_not_mem _ hknot
      simp [hcoeff, hk5, hkj, Polynomial.coeff_X_pow]

/-- If x^n = y^n for integers and n > 0, then x = y or x = -y. -/
lemma putnam_1985_b1_pow_eq_imp_eq_or_neg {n : ℕ} (hn : n ≠ 0) {x y : ℤ} (h : x ^ n = y ^ n) :
    x = y ∨ x = -y := by
  have habs : Int.natAbs (x ^ n) = Int.natAbs (y ^ n) := congrArg Int.natAbs h
  rw [Int.natAbs_pow, Int.natAbs_pow] at habs
  have hnabs : Int.natAbs x = Int.natAbs y := Nat.pow_left_injective hn habs
  exact Int.natAbs_eq_natAbs_iff.mp hnabs

lemma putnam_1985_b1_lower_bound (m : Fin 5 → ℤ) (hm : ∀ i j : Fin 5, i ≠ j → m i ≠ m j) :
    3 ≤ (putnam_1985_b1_poly m).support.card := by
  by_contra hnot
  have hle : (putnam_1985_b1_poly m).support.card ≤ 2 := by omega
  have h5mem : 5 ∈ (putnam_1985_b1_poly m).support := by
    rw [Polynomial.mem_support_iff, putnam_1985_b1_coeff_five]
    norm_num
  have hcardpos : 1 ≤ (putnam_1985_b1_poly m).support.card := Finset.card_pos.mpr ⟨5, h5mem⟩
  have hcard_eq : (putnam_1985_b1_poly m).support.card = 1 ∨ (putnam_1985_b1_poly m).support.card = 2 := by omega
  rcases hcard_eq with hcard1 | hcard2
  · have hS : (putnam_1985_b1_poly m).support = {5} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      have ha5 : a = 5 := by
        have : 5 ∈ ({a} : Finset ℕ) := by rw [← ha]; exact h5mem
        simp at this
        omega
      subst a
      exact ha
    have hp_eq : putnam_1985_b1_poly m = Polynomial.X ^ 5 := by
      ext k
      by_cases hk : k = 5
      · subst k
        simp [putnam_1985_b1_coeff_five]
      · have hknot : k ∉ (putnam_1985_b1_poly m).support := by simp [hS, hk]
        have hcoeff : (putnam_1985_b1_poly m).coeff k = 0 := putnam_1985_b1_coeff_eq_zero_of_not_mem _ hknot
        simp [hcoeff, Polynomial.coeff_X_pow, hk]
    have hzero (i : Fin 5) : m i = 0 := by
      have hr := putnam_1985_b1_poly_eval_root m i
      rw [hp_eq] at hr
      exact (pow_eq_zero_iff (by norm_num : 5 ≠ 0)).mp (by simpa using hr)
    exact hm (0 : Fin 5) 1 (by decide) (by rw [hzero 0, hzero 1])
  · let S := (putnam_1985_b1_poly m).support
    have h5memS : 5 ∈ S := by simpa [S] using h5mem
    have herase : (S.erase 5).card = 1 := by
      rw [Finset.card_erase_of_mem h5memS]
      simp [S, hcard2]
    obtain ⟨j, hjera⟩ := Finset.card_eq_one.mp herase
    have hj_mem_erase : j ∈ S.erase 5 := by rw [hjera]; simp
    have hj_in_S : j ∈ S := (Finset.mem_erase.mp hj_mem_erase).2
    have hj_ne5 : j ≠ 5 := (Finset.mem_erase.mp hj_mem_erase).1
    have hj_in_support : j ∈ (putnam_1985_b1_poly m).support := by simpa [S] using hj_in_S
    have hS_eq : S = {5, j} := by
      rw [← Finset.insert_erase h5memS, hjera]
    have hcoeff_ne : (putnam_1985_b1_poly m).coeff j ≠ 0 := by
      simpa [Polynomial.mem_support_iff] using hj_in_support
    have hj_le5' : j ≤ (putnam_1985_b1_poly m).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    have hj_le5 : j ≤ 5 := by simpa [putnam_1985_b1_poly_natDegree m] using hj_le5'
    have hj_lt5 : j < 5 := lt_of_le_of_ne hj_le5 hj_ne5
    have hp_eq : putnam_1985_b1_poly m = Polynomial.X ^ 5 + Polynomial.C ((putnam_1985_b1_poly m).coeff j) * Polynomial.X ^ j := by
      apply putnam_1985_b1_poly_eq_X5_add m hj_ne5
      intro k hk
      have hk' : k ∈ S := hk
      rw [hS_eq] at hk'
      simpa [Finset.mem_insert, Finset.mem_singleton] using hk'
    let a : ℤ := (putnam_1985_b1_poly m).coeff j
    have hroot (i : Fin 5) : (m i) ^ 5 + a * (m i) ^ j = 0 := by
      have hr := putnam_1985_b1_poly_eval_root m i
      rw [hp_eq] at hr
      simpa [a] using hr
    by_cases hj0 : j = 0
    · subst j
      have hinj : Function.Injective (fun x : ℤ => x ^ 5) :=
        (Odd.strictMono_pow (by decide : Odd 5)).injective
      have hm01 : m (0 : Fin 5) = m 1 := by
        apply hinj
        have h0 := hroot (0 : Fin 5)
        have h1 := hroot (1 : Fin 5)
        norm_num at h0 h1
        linarith
      exact hm (0 : Fin 5) 1 (by decide) hm01
    · have hjpos : 1 ≤ j := by omega
      let n := 5 - j
      have hnpos : 1 ≤ n := by omega
      have hn_ne : n ≠ 0 := by omega
      have hfactor (i : Fin 5) : (m i) ^ j * ((m i) ^ n + a) = 0 := by
        have hr := hroot i
        have h5 : j + n = 5 := by omega
        calc
          (m i) ^ j * ((m i) ^ n + a) = (m i) ^ j * (m i) ^ n + (m i) ^ j * a := by rw [mul_add]
          _ = (m i) ^ (j + n) + a * (m i) ^ j := by rw [← pow_add]; ring
          _ = (m i) ^ 5 + a * (m i) ^ j := by rw [h5]
          _ = 0 := hr
      have hcases (i : Fin 5) : m i = 0 ∨ (m i) ^ n + a = 0 := by
        rcases mul_eq_zero.mp (hfactor i) with hjz | hrest
        · left
          exact (pow_eq_zero_iff hj0).mp hjz
        · right
          exact hrest
      let R : Finset ℤ := Finset.univ.image m
      have hminj : Function.Injective m := by
        intro i k hik
        by_contra hne
        exact hm i k hne hik
      have hRcard : R.card = 5 := by
        dsimp [R]
        rw [Finset.card_image_of_injective _ hminj]
        simp
      let R0 : Finset ℤ := R.filter (fun x => x ≠ 0)
      have hzcard : (R.filter (fun x : ℤ => x = 0)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        have hx0 : x = 0 := (Finset.mem_filter.mp hx).2
        have hy0 : y = 0 := (Finset.mem_filter.mp hy).2
        rw [hx0, hy0]
      have hR0card : 4 ≤ R0.card := by
        have hsum := Finset.card_filter_add_card_filter_not (fun x : ℤ => x ≠ 0) (s := R)
        have hsum' : R0.card + (R.filter (fun x : ℤ => x = 0)).card = 5 := by
          simpa [R0, hRcard] using hsum
        omega
      have hR0nonempty : R0.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x0, hx0R0⟩ := hR0nonempty
      have hpow_of_mem : ∀ x ∈ R0, x ^ n + a = 0 := by
        intro x hx
        have hxR : x ∈ R := (Finset.mem_filter.mp hx).1
        have hxne : x ≠ 0 := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_image.mp hxR with ⟨i, hi, rfl⟩
        rcases hcases i with hi0 | hipow
        · exact False.elim (hxne hi0)
        · exact hipow
      have hx0pow : x0 ^ n + a = 0 := hpow_of_mem x0 hx0R0
      have hsubset : R0 ⊆ ({x0, -x0} : Finset ℤ) := by
        intro x hx
        have hxp : x ^ n + a = 0 := hpow_of_mem x hx
        have heqpow : x ^ n = x0 ^ n := by linarith
        rcases putnam_1985_b1_pow_eq_imp_eq_or_neg hn_ne heqpow with h | h
        · simp [h]
        · simp [h]
      have hR0le : R0.card ≤ 2 := by
        calc
          R0.card ≤ ({x0, -x0} : Finset ℤ).card := Finset.card_le_card hsubset
          _ ≤ 2 := Finset.card_le_two
      omega

def putnam_1985_b1_example : Fin 5 → ℤ := ![-2, -1, 0, 1, 2]

lemma putnam_1985_b1_example_distinct : ∀ i j : Fin 5, i ≠ j → putnam_1985_b1_example i ≠ putnam_1985_b1_example j := by
  decide

lemma putnam_1985_b1_example_support : (putnam_1985_b1_poly putnam_1985_b1_example).support.card = 3 := by
  have hp : putnam_1985_b1_poly putnam_1985_b1_example = Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X := by
    norm_num [putnam_1985_b1_poly, putnam_1985_b1_example, Fin.prod_univ_five]
    ring_nf
  rw [hp]
  have hsupp : (Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X : Polynomial ℤ).support =
      {1, 3, 5} := by
    ext k
    simp [Polynomial.mem_support_iff, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    omega
  rw [hsupp]
  norm_num

def putnam_1985_b1_admissible (k : ℕ) : Prop :=
  ∃ m : Fin 5 → ℤ, (∀ i j : Fin 5, i ≠ j → m i ≠ m j) ∧ (putnam_1985_b1_poly m).support.card = k

theorem putnam_1985_b1 :
    IsLeast {k : ℕ | putnam_1985_b1_admissible k} 3 ∧
    (∀ i j : Fin 5, i ≠ j → putnam_1985_b1_example i ≠ putnam_1985_b1_example j) ∧
    (putnam_1985_b1_poly putnam_1985_b1_example).support.card = 3 := by
  constructor
  · constructor
    · exact ⟨putnam_1985_b1_example, putnam_1985_b1_example_distinct, putnam_1985_b1_example_support⟩
    · intro k hk
      rcases hk with ⟨m, hm, hkcard⟩
      rw [← hkcard]
      exact putnam_1985_b1_lower_bound m hm
  · exact ⟨putnam_1985_b1_example_distinct, putnam_1985_b1_example_support⟩

end Putnam.Y1985.B1
