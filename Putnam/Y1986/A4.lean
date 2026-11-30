import Putnam.Common

/-!
# Putnam 1986 — A4

Statement:
  \item[A--4]
  A \emph{transversal} of an $n\times n$ matrix $A$ consists of $n$
  entries of $A$, no two in the same row or column. Let $f(n)$ be the
  number of $n \times n$ matrices $A$ satisfying the following two
  conditions:
  \begin{enumerate}
  \item[(a)] Each entry $\alpha_{i,j}$ of $A$ is in the set
  $\{-1,0,1\}$.
  \item[(b)] The sum of the $n$ entries of a transversal is the same for
  all transversals of $A$.
  \end{enumerate}
  An example of such a matrix $A$ is
  $$
  A = \left( \begin{array}{ccc} -1 & 0 & -1 \\ 0 & 1 & 0 \\ 0 & 1 & 0
  \end{array}
  \right).
  $$
  Determine with proof a formula for $f(n)$ of the form
  $$
  f(n) = a_1 b_1^n + a_2 b_2^n + a_3 b_3^n + a_4,
  $$
  where the $a_i$'s and $b_i$'s are rational numbers.

The answer is $f(n) = 4^n + 2\cdot 3^n - 4\cdot 2^n + 1$ for $n\ge 1$.
The proof characterises admissible matrices as additively separable
($A_{ij}=r_i+c_j$), normalises by $c_0=0$, and partitions by the minimum
and maximum of the row vector $r$.
-/

namespace Putnam.Y1986.A4

open scoped BigOperators

def digitVal (d : Fin 3) : ℤ := (d : ℤ) - 1
def colVal (c : Fin 5) : ℤ := (c : ℤ) - 2

abbrev Mat (n : ℕ) := Fin n → Fin n → Fin 3

def transversalSum (A : Mat n) (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i, digitVal (A i (σ i))

def conditionB (A : Mat n) : Prop :=
  ∀ σ τ : Equiv.Perm (Fin n), transversalSum A σ = transversalSum A τ

def addSep (A : Mat n) : Prop :=
  ∀ i i' j j', digitVal (A i j) + digitVal (A i' j') =
    digitVal (A i j') + digitVal (A i' j)

def firstIndex (n : ℕ) (hn : 0 < n) : Fin n := ⟨0, hn⟩

lemma digitVal_inj : Function.Injective digitVal := by
  intro a b h
  apply Fin.ext
  simp [digitVal] at h
  omega

lemma colVal_inj : Function.Injective colVal := by
  intro a b h
  apply Fin.ext
  simp [colVal] at h
  omega

def digitOfInt (z : ℤ) (hz : z = -1 ∨ z = 0 ∨ z = 1) : Fin 3 :=
  ⟨(z + 1).toNat, by rcases hz with rfl | rfl | rfl <;> norm_num⟩

lemma digitVal_ofInt (z : ℤ) (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    digitVal (digitOfInt z hz) = z := by
  rcases hz with rfl | rfl | rfl <;> norm_num [digitOfInt, digitVal]

lemma digitOfInt_val (z : ℤ) (hz : z = -1 ∨ z = 0 ∨ z = 1) (d : Fin 3)
    (hd : digitVal d = z) : digitOfInt z hz = d := by
  apply Fin.ext
  simp [digitOfInt]
  rw [← hd]
  simp [digitVal]

def colOfInt (z : ℤ) (hz : -2 ≤ z ∧ z ≤ 2) : Fin 5 :=
  ⟨(z + 2).toNat, by omega⟩

lemma colVal_ofInt (z : ℤ) (hz : -2 ≤ z ∧ z ≤ 2) :
    colVal (colOfInt z hz) = z := by
  rw [colVal, colOfInt]
  have hnonneg : 0 ≤ z + 2 := by omega
  rw [Int.toNat_of_nonneg hnonneg]
  norm_num

lemma colOfInt_val (z : ℤ) (hz : -2 ≤ z ∧ z ≤ 2) (c : Fin 5)
    (hc : colVal c = z) : colOfInt z hz = c := by
  apply Fin.ext
  simp [colOfInt]
  rw [← hc]
  simp [colVal]

lemma digitVal_bounds (d : Fin 3) : -1 ≤ digitVal d ∧ digitVal d ≤ 1 := by
  fin_cases d <;> norm_num [digitVal]

lemma digitVal_mem (d : Fin 3) : digitVal d = -1 ∨ digitVal d = 0 ∨ digitVal d = 1 := by
  fin_cases d <;> norm_num [digitVal]

def paramOK {n : ℕ} (i0 : Fin n) (p : (Fin n → Fin 5) × (Fin n → Fin 3)) : Prop :=
  p.1 i0 = 2 ∧ ∀ i j, digitVal (p.2 i) + colVal (p.1 j) = -1 ∨
    digitVal (p.2 i) + colVal (p.1 j) = 0 ∨ digitVal (p.2 i) + colVal (p.1 j) = 1

def paramEquiv (n : ℕ) (hn : 0 < n) :
    {A : Mat n // addSep A} ≃
      {p : (Fin n → Fin 5) × (Fin n → Fin 3) // paramOK (firstIndex n hn) p} where
  toFun A := by
    let c : Fin n → Fin 5 := fun j => colOfInt
      (digitVal (A.1 (firstIndex n hn) j) - digitVal (A.1 (firstIndex n hn) (firstIndex n hn)))
      (by
        have hj := digitVal_bounds (A.1 (firstIndex n hn) j)
        have hi := digitVal_bounds (A.1 (firstIndex n hn) (firstIndex n hn))
        constructor <;> linarith)
    let r : Fin n → Fin 3 := fun i => A.1 i (firstIndex n hn)
    refine ⟨(c, r), ?_⟩
    constructor
    · dsimp [c]
      apply colVal_inj
      rw [colVal_ofInt]
      norm_num [colVal]
    · intro i j
      dsimp [c, r]
      rw [colVal_ofInt]
      have h := A.2 i (firstIndex n hn) j (firstIndex n hn)
      have hz : digitVal (A.1 i (firstIndex n hn)) +
          (digitVal (A.1 (firstIndex n hn) j) - digitVal (A.1 (firstIndex n hn) (firstIndex n hn))) =
          digitVal (A.1 i j) := by linarith
      rw [hz]
      exact digitVal_mem (A.1 i j)
  invFun p := by
    let A : Mat n := fun i j =>
      digitOfInt (digitVal (p.1.2 i) + colVal (p.1.1 j)) (p.2.2 i j)
    refine ⟨A, ?_⟩
    intro i i' j j'
    dsimp [A]
    simp only [digitVal_ofInt]
    ring
  left_inv A := by
    apply Subtype.ext
    funext i j
    apply digitVal_inj
    rw [digitVal_ofInt, colVal_ofInt]
    have h := A.2 i (firstIndex n hn) j (firstIndex n hn)
    linarith
  right_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨c, r⟩, hp⟩
    dsimp
    apply Prod.ext
    · funext j
      have hc0 : c (firstIndex n hn) = 2 := by simpa using hp.1
      have hcol0 : colVal (c (firstIndex n hn)) = 0 := by
        rw [hc0]
        norm_num [colVal]
      apply colVal_inj
      rw [colVal_ofInt]
      have h1 := digitVal_ofInt (digitVal (r (firstIndex n hn)) + colVal (c j))
        (hp.2 (firstIndex n hn) j)
      have h2 := digitVal_ofInt (digitVal (r (firstIndex n hn)) +
        colVal (c (firstIndex n hn))) (hp.2 (firstIndex n hn) (firstIndex n hn))
      rw [h1, h2, hcol0]
      ring
    · funext i
      have hc0 : c (firstIndex n hn) = 2 := by simpa using hp.1
      have hcol0 : colVal (c (firstIndex n hn)) = 0 := by
        rw [hc0]
        norm_num [colVal]
      apply digitVal_inj
      rw [digitVal_ofInt, hcol0]
      ring

lemma exists_perm_map (n : ℕ) (i i' j j' : Fin n) (hii : i ≠ i') (hjj : j ≠ j') :
    ∃ σ : Equiv.Perm (Fin n), σ i = j ∧ σ i' = j' := by
  by_cases hij : i = j
  · subst j
    refine ⟨Equiv.swap i' j', ?_, ?_⟩
    · exact Equiv.swap_apply_of_ne_of_ne (a := i') (b := j') (x := i) hii hjj
    · exact Equiv.swap_apply_left i' j'
  by_cases hi'j' : i' = j'
  · subst j'
    refine ⟨Equiv.swap i j, ?_, ?_⟩
    · exact Equiv.swap_apply_left i j
    · exact Equiv.swap_apply_of_ne_of_ne (a := i) (b := j) (x := i') hii.symm hjj.symm
  by_cases hij' : i = j'
  · subst j'
    by_cases hi'j : i' = j
    · subst j
      refine ⟨Equiv.swap i i', ?_, ?_⟩
      · exact Equiv.swap_apply_left i i'
      · exact Equiv.swap_apply_right i i'
    · refine ⟨(Equiv.swap i' i) * (Equiv.swap i j), ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_left i j]
        exact Equiv.swap_apply_of_ne_of_ne (a := i') (b := i) (x := j)
          (fun h => hi'j h.symm) (fun h => hij h.symm)
      · simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (a := i) (b := j) (x := i')
          (fun h => hii h.symm) hi'j]
        exact Equiv.swap_apply_left i' i
  · refine ⟨(Equiv.swap i j) * (Equiv.swap i' j'), ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (a := i') (b := j') (x := i) hii hij']
      exact Equiv.swap_apply_left i j
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left i' j']
      exact Equiv.swap_apply_of_ne_of_ne (a := i) (b := j) (x := j')
        (fun h => hij' h.symm) (fun h => hjj h.symm)

lemma conditionB_of_addSep (A : Mat n) (hA : addSep A) : conditionB A := by
  by_cases hn : n = 0
  · subst n
    intro σ τ
    simp [transversalSum]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let i0 : Fin n := ⟨0, hnpos⟩
    have hentry : ∀ i j, digitVal (A i j) =
        digitVal (A i i0) + digitVal (A i0 j) - digitVal (A i0 i0) := by
      intro i j
      have h := hA i i0 j i0
      linarith
    have hformula : ∀ σ : Equiv.Perm (Fin n),
        transversalSum A σ = (∑ i, digitVal (A i i0)) + (∑ j, digitVal (A i0 j)) -
          n * digitVal (A i0 i0) := by
      intro σ
      have hσ : (∑ i, digitVal (A i0 (σ i))) = ∑ j, digitVal (A i0 j) := by
        simpa using (Equiv.sum_comp σ (fun j => digitVal (A i0 j)))
      calc
        transversalSum A σ
            = ∑ i, (digitVal (A i i0) + digitVal (A i0 (σ i)) - digitVal (A i0 i0)) := by
                simp only [transversalSum]
                apply Finset.sum_congr rfl
                intro i hi
                rw [hentry i (σ i)]
        _ = (∑ i, digitVal (A i i0)) + (∑ i, digitVal (A i0 (σ i))) -
            n * digitVal (A i0 i0) := by
                simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.card_fin]
        _ = (∑ i, digitVal (A i i0)) + (∑ j, digitVal (A i0 j)) -
            n * digitVal (A i0 i0) := by rw [hσ]
    intro σ τ
    exact (hformula σ).trans (hformula τ).symm

lemma addSep_of_conditionB (A : Mat n) (hA : conditionB A) : addSep A := by
  intro i i' j j'
  by_cases hii : i = i'
  · subst i'
    ac_rfl
  by_cases hjj : j = j'
  · subst j'
    ac_rfl
  obtain ⟨σ, hσi, hσi'⟩ := exists_perm_map n i i' j j' hii hjj
  let τ : Equiv.Perm (Fin n) := (Equiv.swap j j') * σ
  have hτi : τ i = j' := by
    dsimp [τ]
    rw [hσi]
    exact Equiv.swap_apply_left j j'
  have hτi' : τ i' = j := by
    dsimp [τ]
    rw [hσi']
    exact Equiv.swap_apply_right j j'
  have hsame : ∀ k, k ≠ i → k ≠ i' → τ k = σ k := by
    intro k hki hki'
    dsimp [τ]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro hk
      have : k = i := σ.injective (hk.trans hσi.symm)
      exact hki this
    · intro hk
      have : k = i' := σ.injective (hk.trans hσi'.symm)
      exact hki' this
  let g : Fin n → ℤ := fun k => digitVal (A k (σ k)) - digitVal (A k (τ k))
  have heq : (∑ k, digitVal (A k (σ k))) = ∑ k, digitVal (A k (τ k)) := by
    simpa [transversalSum] using hA σ τ
  have hsumg : (∑ k, g k) = 0 := by
    dsimp [g]
    rw [Finset.sum_sub_distrib, heq]
    exact sub_self _
  have hgothers : ∀ k, k ≠ i → k ≠ i' → g k = 0 := by
    intro k hki hki'
    simp [g, hsame k hki hki']
  have hsum_erase : (∑ k ∈ Finset.univ.erase i, g k) = g i' := by
    apply Finset.sum_eq_single i'
    · intro b hb hbi'
      exact hgothers b (by simpa using (Finset.mem_erase.mp hb).1) hbi'
    · intro hnot
      exact (hnot (Finset.mem_erase.mpr ⟨fun h => hii h.symm, Finset.mem_univ _⟩)).elim
  have hsumdecomp : (∑ k, g k) = g i + (∑ k ∈ Finset.univ.erase i, g k) := by
    rw [← Finset.sum_erase_add (Finset.univ) g (Finset.mem_univ i)]
    abel
  have hzero : g i + g i' = 0 := by linarith
  dsimp [g] at hzero
  rw [hσi, hτi, hσi', hτi'] at hzero
  linarith

lemma conditionB_iff_addSep (A : Mat n) : conditionB A ↔ addSep A :=
  ⟨addSep_of_conditionB A, conditionB_of_addSep A⟩


def subtypePiEquivFun {α : Type} {β : Type} (p : β → Prop) :
    {g : α → β // ∀ i, p (g i)} ≃ (α → {b : β // p b}) where
  toFun f i := ⟨f.1 i, f.2 i⟩
  invFun g := ⟨fun i => (g i).1, fun i => (g i).2⟩
  left_inv f := by ext i; rfl
  right_inv g := by funext i; ext; rfl

def eqToUnit {k : ℕ} (a : Fin (k + 1)) : {y : Fin (k + 1) // y = a} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨a, rfl⟩
  left_inv y := Subtype.ext y.2.symm
  right_inv _ := rfl

lemma card_subtype_ne (k : ℕ) (a : Fin (k + 1)) :
    Fintype.card {y : Fin (k + 1) // y ≠ a} = k := by
  classical
  have hc := Fintype.card_subtype_compl (p := fun y : Fin (k + 1) => y = a)
  have hsingle : Fintype.card {y : Fin (k + 1) // y = a} = 1 := by
    rw [Fintype.card_congr (eqToUnit a)]
    simp
  have htot : Fintype.card (Fin (k + 1)) = k + 1 := by simp
  have hc' := hc
  rw [hsingle, htot] at hc'
  have hc'' : Fintype.card {y : Fin (k + 1) // y ≠ a} = (k + 1) - 1 := hc'
  omega

lemma card_avoid_one (m k : ℕ) (a : Fin (k + 1)) :
    Fintype.card {f : Fin m → Fin (k + 1) // ∀ i, f i ≠ a} = k ^ m := by
  calc
    Fintype.card {f : Fin m → Fin (k + 1) // ∀ i, f i ≠ a}
        = Fintype.card (Fin m → {y : Fin (k + 1) // y ≠ a}) := by
            exact Fintype.card_congr (subtypePiEquivFun (fun y : Fin (k + 1) => y ≠ a))
    _ = (Fintype.card {y : Fin (k + 1) // y ≠ a}) ^ m := by simp
    _ = k ^ m := by rw [card_subtype_ne]

lemma card_avoid_two (m k : ℕ) (a b : Fin (k + 2)) (hab : a ≠ b) :
    Fintype.card {f : Fin m → Fin (k + 2) // ∀ i, f i ≠ a ∧ f i ≠ b} = k ^ m := by
  classical
  have htot : Fintype.card {y : Fin (k + 2) // y ≠ a} = k + 1 := card_subtype_ne (k + 1) a
  have hba : b ≠ a := fun h => hab h.symm
  have hsingle : Fintype.card {y : {y : Fin (k + 2) // y ≠ a} // y.1 = b} = 1 := by
    let e : {y : {y : Fin (k + 2) // y ≠ a} // y.1 = b} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨b, hba⟩, rfl⟩
        left_inv := by
          intro y
          apply Subtype.ext
          apply Subtype.ext
          exact y.2.symm
        right_inv := by intro y; cases y; rfl }
    rw [Fintype.card_congr e]
    simp
  have hc := Fintype.card_subtype_compl
    (p := fun y : {y : Fin (k + 2) // y ≠ a} => y.1 = b)
  have hcard : Fintype.card {y : {y : Fin (k + 2) // y ≠ a} // y.1 ≠ b} = k := by
    have hc' := hc
    rw [htot, hsingle] at hc'
    have hc'' : Fintype.card {y : {y : Fin (k + 2) // y ≠ a} // y.1 ≠ b} = (k + 1) - 1 := hc'
    omega
  let E : {f : Fin m → Fin (k + 2) // ∀ i, f i ≠ a ∧ f i ≠ b} ≃
      {g : Fin m → {y : Fin (k + 2) // y ≠ a} // ∀ i, (g i).1 ≠ b} :=
    { toFun := fun f => ⟨fun i => ⟨f.1 i, (f.2 i).1⟩, fun i => (f.2 i).2⟩
      invFun := fun g => ⟨fun i => (g.1 i).1, fun i => ⟨(g.1 i).2, (g.2 i)⟩⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext i
        rfl
      right_inv := by
        intro g
        apply Subtype.ext
        funext i
        ext
        rfl }
  calc
    Fintype.card {f : Fin m → Fin (k + 2) // ∀ i, f i ≠ a ∧ f i ≠ b}
        = Fintype.card {g : Fin m → {y : Fin (k + 2) // y ≠ a} // ∀ i, (g i).1 ≠ b} :=
            Fintype.card_congr E
    _ = Fintype.card (Fin m → {y : {y : Fin (k + 2) // y ≠ a} // y.1 ≠ b}) := by
            exact Fintype.card_congr
              (subtypePiEquivFun (fun y : {y : Fin (k + 2) // y ≠ a} => y.1 ≠ b))
    _ = (Fintype.card {y : {y : Fin (k + 2) // y ≠ a} // y.1 ≠ b}) ^ m := by simp
    _ = k ^ m := by rw [hcard]

lemma card_hit_one (m k : ℕ) (a : Fin (k + 1)) :
    Fintype.card {f : Fin m → Fin (k + 1) // ∃ i, f i = a} = (k + 1) ^ m - k ^ m := by
  classical
  have hc := Fintype.card_subtype_compl
    (p := fun f : Fin m → Fin (k + 1) => ∀ i, f i ≠ a)
  have hno := card_avoid_one m k a
  have htot : Fintype.card (Fin m → Fin (k + 1)) = (k + 1) ^ m := by simp
  simpa only [not_forall, not_not, hno, htot] using hc

lemma two_mul_le_add_pow (k m : ℕ) : 2 * (k + 1) ^ m ≤ (k + 2) ^ m + k ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [pow_succ, pow_succ, pow_succ]
      have hck : k ^ m ≤ (k + 2) ^ m := Nat.pow_le_pow_left (by omega) m
      nlinarith

lemma card_hit_two (m k : ℕ) (a b : Fin (k + 2)) (hab : a ≠ b) :
    Fintype.card {f : Fin m → Fin (k + 2) // (∃ i, f i = a) ∧ (∃ i, f i = b)} =
      (k + 2) ^ m + k ^ m - 2 * (k + 1) ^ m := by
  classical
  have hA : Fintype.card {f : Fin m → Fin (k + 2) // ∃ i, f i = a} =
      (k + 2) ^ m - (k + 1) ^ m := by
    have hc := Fintype.card_subtype_compl
      (p := fun f : Fin m → Fin (k + 2) => ∀ i, f i ≠ a)
    have hno := card_avoid_one m (k + 1) a
    have htot : Fintype.card (Fin m → Fin (k + 2)) = (k + 2) ^ m := by simp
    simpa only [not_forall, not_not, hno, htot] using hc
  have hB : Fintype.card {f : Fin m → Fin (k + 2) // ∃ i, f i = b} =
      (k + 2) ^ m - (k + 1) ^ m := by
    have hc := Fintype.card_subtype_compl
      (p := fun f : Fin m → Fin (k + 2) => ∀ i, f i ≠ b)
    have hno := card_avoid_one m (k + 1) b
    have htot : Fintype.card (Fin m → Fin (k + 2)) = (k + 2) ^ m := by simp
    simpa only [not_forall, not_not, hno, htot] using hc
  have hU : Fintype.card {f : Fin m → Fin (k + 2) //
      (∃ i, f i = a) ∨ (∃ i, f i = b)} = (k + 2) ^ m - k ^ m := by
    have hc := Fintype.card_subtype_compl
      (p := fun f : Fin m → Fin (k + 2) => ∀ i, f i ≠ a ∧ f i ≠ b)
    have hno := card_avoid_two m k a b hab
    have htot : Fintype.card (Fin m → Fin (k + 2)) = (k + 2) ^ m := by simp
    simpa only [not_forall, not_and_or, not_not, exists_or, hno, htot] using hc
  let Afs : Finset (Fin m → Fin (k + 2)) := Finset.univ.filter (fun f => ∃ i, f i = a)
  let Bfs : Finset (Fin m → Fin (k + 2)) := Finset.univ.filter (fun f => ∃ i, f i = b)
  have hid := Finset.card_union_add_card_inter Afs Bfs
  have hAfs : Afs.card = (k + 2) ^ m - (k + 1) ^ m := by
    rw [← Fintype.card_subtype]
    exact hA
  have hBfs : Bfs.card = (k + 2) ^ m - (k + 1) ^ m := by
    rw [← Fintype.card_subtype]
    exact hB
  have hUfs : (Afs ∪ Bfs).card = (k + 2) ^ m - k ^ m := by
    have hs : Afs ∪ Bfs = Finset.univ.filter (fun f => (∃ i, f i = a) ∨ (∃ i, f i = b)) := by
      ext f
      simp [Afs, Bfs]
    rw [hs, ← Fintype.card_subtype]
    exact hU
  have hintfs : (Afs ∩ Bfs).card = Fintype.card
      {f : Fin m → Fin (k + 2) // (∃ i, f i = a) ∧ (∃ i, f i = b)} := by
    have hs : Afs ∩ Bfs = Finset.univ.filter (fun f => (∃ i, f i = a) ∧ (∃ i, f i = b)) := by
      ext f
      simp [Afs, Bfs]
    rw [hs, ← Fintype.card_subtype]
  rw [hAfs, hBfs, hUfs, hintfs] at hid
  have hle0 : k ^ m ≤ (k + 2) ^ m := Nat.pow_le_pow_left (by omega) m
  have hle2 : (k + 1) ^ m ≤ (k + 2) ^ m := Nat.pow_le_pow_left (by omega) m
  have hidz : (((k + 2) ^ m - k ^ m : ℕ) : ℤ) +
      (Fintype.card {f : Fin m → Fin (k + 2) // (∃ i, f i = a) ∧ (∃ i, f i = b)} : ℤ) =
      (((k + 2) ^ m - (k + 1) ^ m : ℕ) : ℤ) +
        (((k + 2) ^ m - (k + 1) ^ m : ℕ) : ℤ) := by
    exact_mod_cast hid
  rw [Nat.cast_sub hle0, Nat.cast_sub hle2] at hidz
  have hz : (Fintype.card {f : Fin m → Fin (k + 2) // (∃ i, f i = a) ∧ (∃ i, f i = b)} : ℤ) =
      (((k + 2) ^ m : ℕ) : ℤ) - 2 * (((k + 1) ^ m : ℕ) : ℤ) + ((k ^ m : ℕ) : ℤ) := by
    linarith
  have hcast : ((((k + 2) ^ m + k ^ m) - 2 * (k + 1) ^ m : ℕ) : ℤ) =
      (((k + 2) ^ m : ℕ) : ℤ) + ((k ^ m : ℕ) : ℤ) - 2 * (((k + 1) ^ m : ℕ) : ℤ) := by
    rw [Nat.cast_sub (two_mul_le_add_pow k m), Nat.cast_add]
    norm_num [Nat.cast_mul]
  apply Nat.cast_injective (R := ℤ)
  linarith

def rMin {n : ℕ} (r : Fin n → Fin 3) : Fin 3 :=
  if ∃ i, r i = (0 : Fin 3) then 0 else if ∃ i, r i = (1 : Fin 3) then 1 else 2

def rMax {n : ℕ} (r : Fin n → Fin 3) : Fin 3 :=
  if ∃ i, r i = (2 : Fin 3) then 2 else if ∃ i, r i = (1 : Fin 3) then 1 else 0

lemma rMin_spec {n : ℕ} (hn : 0 < n) (r : Fin n → Fin 3) :
    (∃ i, r i = rMin r) ∧ ∀ i, rMin r ≤ r i := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  by_cases h0 : ∃ i, r i = (0 : Fin 3)
  · simp [rMin, h0]
  by_cases h1 : ∃ i, r i = (1 : Fin 3)
  · simp [rMin, h0, h1]
    intro i
    generalize hri : r i = x
    fin_cases x <;> simp_all
  · simp [rMin, h0, h1]
    constructor
    · refine ⟨i0, ?_⟩
      generalize hri : r i0 = x
      fin_cases x <;> simp_all
    · intro i
      generalize hri : r i = x
      fin_cases x <;> simp_all

lemma rMax_spec {n : ℕ} (hn : 0 < n) (r : Fin n → Fin 3) :
    (∃ i, r i = rMax r) ∧ ∀ i, r i ≤ rMax r := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  by_cases h2 : ∃ i, r i = (2 : Fin 3)
  · simp [rMax, h2]
    intro i
    generalize hri : r i = x
    fin_cases x <;> simp_all
  by_cases h1 : ∃ i, r i = (1 : Fin 3)
  · simp [rMax, h2, h1]
    intro i
    generalize hri : r i = x
    fin_cases x <;> simp_all
  · simp [rMax, h2, h1]
    constructor
    · refine ⟨i0, ?_⟩
      generalize hri : r i0 = x
      fin_cases x <;> simp_all
    · intro i
      generalize hri : r i = x
      fin_cases x <;> simp_all

lemma rMin_eq_of_bounds {n : ℕ} (r : Fin n → Fin 3) (p : Fin 3)
    (hp1 : ∃ i, r i = p) (hp2 : ∀ i, p ≤ r i) : rMin r = p := by
  classical
  by_cases hp0 : p = (0 : Fin 3)
  · subst p
    simp [rMin, hp1]
  by_cases hpone : p = (1 : Fin 3)
  · subst p
    have h0 : ¬ ∃ i, r i = (0 : Fin 3) := by
      rintro ⟨i, hi⟩
      have := hp2 i
      simp [hi] at this
    simp [rMin, h0, hp1]
  · have hptwo : p = (2 : Fin 3) := by
      fin_cases p <;> simp_all
    subst p
    have h0 : ¬ ∃ i, r i = (0 : Fin 3) := by
      rintro ⟨i, hi⟩
      have := hp2 i
      simp [hi] at this
    have h1 : ¬ ∃ i, r i = (1 : Fin 3) := by
      rintro ⟨i, hi⟩
      have := hp2 i
      simp [hi] at this
    simp [rMin, h0, h1]

lemma rMax_eq_of_bounds {n : ℕ} (r : Fin n → Fin 3) (q : Fin 3)
    (hq1 : ∃ i, r i = q) (hq2 : ∀ i, r i ≤ q) : rMax r = q := by
  classical
  by_cases hqtwo : q = (2 : Fin 3)
  · subst q
    simp [rMax, hq1]
  by_cases hqone : q = (1 : Fin 3)
  · subst q
    have h2 : ¬ ∃ i, r i = (2 : Fin 3) := by
      rintro ⟨i, hi⟩
      have := hq2 i
      simp [hi] at this
    simp [rMax, h2, hq1]
  · have hqzero : q = (0 : Fin 3) := by
      fin_cases q <;> simp_all
    subst q
    have h2 : ¬ ∃ i, r i = (2 : Fin 3) := by
      rintro ⟨i, hi⟩
      have := hq2 i
      simp [hi] at this
    have h1 : ¬ ∃ i, r i = (1 : Fin 3) := by
      rintro ⟨i, hi⟩
      have := hq2 i
      simp [hi] at this
    simp [rMax, h2, h1]

def finIntervalEquiv {N : ℕ} (lo hi : Fin N) (hle : lo ≤ hi) :
    {x : Fin N // lo ≤ x ∧ x ≤ hi} ≃ Fin (hi.val - lo.val + 1) where
  toFun x := ⟨x.1.val - lo.val, by omega⟩
  invFun t := ⟨⟨t.val + lo.val, by omega⟩, by
    change lo.val ≤ t.val + lo.val
    omega, by
    change t.val + lo.val ≤ hi.val
    omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change x.1.val - lo.val + lo.val = x.1.val
    have hx := x.2.1
    change lo.val ≤ x.1.val at hx
    omega
  right_inv t := by
    apply Fin.ext
    change t.val + lo.val - lo.val = t.val
    omega

example (m : ℕ) (lo hi : Fin 5) (hle : lo ≤ hi) :
    Fintype.card (Fin m → {x : Fin 5 // lo ≤ x ∧ x ≤ hi}) = (hi.val - lo.val + 1) ^ m := by
  rw [Fintype.card_fun]
  have hc := Fintype.card_congr (finIntervalEquiv lo hi hle)
  rw [Fintype.card_fin] at hc
  rw [hc]
  simp

noncomputable def f (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {A : Mat n // conditionB A}

def csetEquiv (m : ℕ) (lo hi : ℕ) (_hlohi : lo ≤ hi) (hlo : lo ≤ 2) (hhi : 2 ≤ hi) :
    {c : Fin (m + 1) → Fin 5 // c 0 = 2 ∧ ∀ j, lo ≤ (c j).val ∧ (c j).val ≤ hi} ≃
      (Fin m → {x : Fin 5 // lo ≤ x.val ∧ x.val ≤ hi}) where
  toFun c k := ⟨c.1 k.succ, c.2.2 k.succ⟩
  invFun g := ⟨Fin.cons (⟨2, by omega⟩ : Fin 5) (fun k => (g k).1), by
    constructor
    · rfl
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · change lo ≤ 2 ∧ 2 ≤ hi
        exact ⟨hlo, hhi⟩
      · change lo ≤ (g k).1.val ∧ (g k).1.val ≤ hi
        exact (g k).2⟩
  left_inv c := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact c.2.1.symm
    · rfl
  right_inv g := by
    funext k
    apply Subtype.ext
    rfl

lemma card_cset (m : ℕ) (p q : Fin 3) (hpq : p ≤ q) :
    Fintype.card {c : Fin (m + 1) → Fin 5 // c 0 = 2 ∧
      ∀ j, 2 - p.val ≤ (c j).val ∧ (c j).val ≤ 4 - q.val} =
      (3 - (q.val - p.val)) ^ m := by
  classical
  let lo : Fin 5 := ⟨2 - p.val, by omega⟩
  let hi : Fin 5 := ⟨4 - q.val, by omega⟩
  have hle : lo ≤ hi := by
    change 2 - p.val ≤ 4 - q.val
    omega
  have hE := Fintype.card_congr (csetEquiv m (2 - p.val) (4 - q.val) (by omega) (by omega) (by omega))
  have hc : Fintype.card {x : Fin 5 // 2 - p.val ≤ x.val ∧ x.val ≤ 4 - q.val} =
      hi.val - lo.val + 1 := by
    exact (Fintype.card_congr (finIntervalEquiv lo hi hle)).trans (by rw [Fintype.card_fin])
  rw [hE, Fintype.card_fun, hc]
  dsimp [lo, hi]
  have heqk : 4 - q.val - (2 - p.val) + 1 = 3 - (q.val - p.val) := by omega
  rw [heqk]
  simp

lemma card_rset (m : ℕ) (p q : Fin 3) (hpq : p ≤ q) :
    Fintype.card {r : Fin (m + 1) → Fin 3 //
      (∀ i, p ≤ r i ∧ r i ≤ q) ∧ (∃ i, r i = p) ∧ (∃ i, r i = q)} =
      if p = q then 1 else
        (q.val - p.val + 1) ^ (m + 1) + (q.val - p.val - 1) ^ (m + 1) -
          2 * (q.val - p.val) ^ (m + 1) := by
  classical
  by_cases heq : p = q
  · subst q
    simp
    let E : {r : Fin (m + 1) → Fin 3 //
      (∀ i, p ≤ r i ∧ r i ≤ p) ∧ (∃ i, r i = p)} ≃ PUnit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => p, by
          constructor
          · intro i; exact ⟨le_rfl, le_rfl⟩
          exact ⟨⟨0, by omega⟩, rfl⟩⟩
        left_inv := by
          intro r
          apply Subtype.ext
          funext i
          exact le_antisymm ((r.2.1 i).1) ((r.2.1 i).2)
        right_inv := by intro u; cases u; rfl }
    rw [Fintype.card_congr E]
    simp
  · rw [ite_eq_right heq]
    have hlt : p < q := lt_of_le_of_ne hpq heq
    let L := q.val - p.val + 1
    have hL2 : 2 ≤ L := by
      have hpv : p.val < q.val := by exact_mod_cast hlt
      dsimp [L]
      omega
    let e := finIntervalEquiv p q hpq
    have hep : e ⟨p, le_rfl, hpq⟩ = (0 : Fin L) := by
      apply Fin.ext
      dsimp [e, finIntervalEquiv, L]
      omega
    have heq' : e ⟨q, hpq, le_rfl⟩ = (Fin.last (L - 1) : Fin L) := by
      apply Fin.ext
      dsimp [e, finIntervalEquiv, L]
    let E : {r : Fin (m + 1) → Fin 3 //
      (∀ i, p ≤ r i ∧ r i ≤ q) ∧ (∃ i, r i = p) ∧ (∃ i, r i = q)} ≃
      {s : Fin (m + 1) → Fin L // (∃ i, s i = 0) ∧ (∃ i, s i = Fin.last (L - 1))} :=
      { toFun := fun r => ⟨fun i => e ⟨r.1 i, (r.2.1 i).1, (r.2.1 i).2⟩, by
          constructor
          · rcases r.2.2.1 with ⟨i, hi⟩
            refine ⟨i, ?_⟩
            change e ⟨r.1 i, (r.2.1 i).1, (r.2.1 i).2⟩ = 0
            have hs : (⟨r.1 i, (r.2.1 i).1, (r.2.1 i).2⟩ : {x : Fin 3 // p ≤ x ∧ x ≤ q}) =
                ⟨p, le_rfl, hpq⟩ := Subtype.ext hi
            rw [hs, hep]
          · rcases r.2.2.2 with ⟨i, hi⟩
            refine ⟨i, ?_⟩
            change e ⟨r.1 i, (r.2.1 i).1, (r.2.1 i).2⟩ = Fin.last (L - 1)
            have hs : (⟨r.1 i, (r.2.1 i).1, (r.2.1 i).2⟩ : {x : Fin 3 // p ≤ x ∧ x ≤ q}) =
                ⟨q, hpq, le_rfl⟩ := Subtype.ext hi
            rw [hs, heq']⟩
        invFun := fun s => ⟨fun i => (e.symm (s.1 i)).1, by
          constructor
          · intro i
            exact ⟨(e.symm (s.1 i)).2.1, (e.symm (s.1 i)).2.2⟩
          constructor
          · rcases s.2.1 with ⟨i, hi⟩
            refine ⟨i, ?_⟩
            have hsub : e.symm (s.1 i) = ⟨p, le_rfl, hpq⟩ := by
              apply e.injective
              rw [e.apply_symm_apply, hi, hep]
            exact congrArg Subtype.val hsub
          · rcases s.2.2 with ⟨i, hi⟩
            refine ⟨i, ?_⟩
            have hsub : e.symm (s.1 i) = ⟨q, hpq, le_rfl⟩ := by
              apply e.injective
              rw [e.apply_symm_apply, hi, heq']
            exact congrArg Subtype.val hsub⟩
        left_inv := by
          intro r
          apply Subtype.ext
          funext i
          exact congrArg Subtype.val (e.symm_apply_apply ⟨r.1 i, (r.2.1 i).1, (r.2.1 i).2⟩)
        right_inv := by
          intro s
          apply Subtype.ext
          funext i
          exact e.apply_symm_apply (s.1 i) }
    rw [Fintype.card_congr E]
    let k := L - 2
    have hk : k + 2 = L := by dsimp [k]; omega
    have h01 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    let ce : Fin (k + 2) ≃ Fin L := finCongr hk
    have hce0 : ce (0 : Fin (k + 2)) = (0 : Fin L) := by
      apply Fin.ext
      dsimp [ce]
    have hcel : ce (Fin.last (k + 1)) = (Fin.last (L - 1) : Fin L) := by
      apply Fin.ext
      dsimp [ce]
      omega
    let E2 : {g : Fin (m + 1) → Fin (k + 2) //
        (∃ i, g i = 0) ∧ (∃ i, g i = Fin.last (k + 1))} ≃
        {s : Fin (m + 1) → Fin L // (∃ i, s i = 0) ∧ (∃ i, s i = Fin.last (L - 1))} :=
      { toFun := fun g => ⟨fun i => ce (g.1 i), by
          constructor
          · rcases g.2.1 with ⟨i, hi⟩
            refine ⟨i, ?_⟩
            change ce (g.1 i) = 0
            rw [hi, hce0]
          · rcases g.2.2 with ⟨i, hi⟩
            refine ⟨i, ?_⟩
            change ce (g.1 i) = Fin.last (L - 1)
            rw [hi, hcel]⟩
        invFun := fun s => ⟨fun i => ce.symm (s.1 i), by
          constructor
          · rcases s.2.1 with ⟨i, hi⟩
            exact ⟨i, by
              apply ce.injective
              rw [ce.apply_symm_apply, hi, hce0]⟩
          · rcases s.2.2 with ⟨i, hi⟩
            exact ⟨i, by
              apply ce.injective
              rw [ce.apply_symm_apply, hi, hcel]⟩⟩
        left_inv := by intro g; apply Subtype.ext; funext i; simp [ce]
        right_inv := by intro s; apply Subtype.ext; funext i; simp [ce] }
    rw [← Fintype.card_congr E2]
    have htarget :
        (q.val - p.val + 1) ^ (m + 1) + (q.val - p.val - 1) ^ (m + 1) -
            2 * (q.val - p.val) ^ (m + 1) =
          (k + 2) ^ (m + 1) + k ^ (m + 1) - 2 * (k + 1) ^ (m + 1) := by
      dsimp [k, L]
      rw [show (q.val - p.val + 1 - 2) + 2 = q.val - p.val + 1 by omega]
      rw [show q.val - p.val + 1 - 2 = q.val - p.val - 1 by omega]
      rw [show q.val - p.val - 1 + 1 = q.val - p.val by omega]
    rw [htarget]
    rw [card_hit_two (m + 1) k (0 : Fin (k + 2)) (Fin.last (k + 1)) h01]

abbrev Pairs (m : ℕ) :=
  {p : (Fin (m + 1) → Fin 5) × (Fin (m + 1) → Fin 3) //
    paramOK (firstIndex (m + 1) (Nat.succ_pos m)) p}

abbrev Fiber (m : ℕ) (p q : Fin 3) :=
  {x : Pairs m // rMin x.1.2 = p ∧ rMax x.1.2 = q}

def fiberEquiv (m : ℕ) (p q : Fin 3) :
    Fiber m p q ≃
      ({c : Fin (m + 1) → Fin 5 // c 0 = 2 ∧
          ∀ j, 2 - p.val ≤ (c j).val ∧ (c j).val ≤ 4 - q.val} ×
       {r : Fin (m + 1) → Fin 3 //
          (∀ i, p ≤ r i ∧ r i ≤ q) ∧ (∃ i, r i = p) ∧ (∃ i, r i = q)}) where
  toFun x := by
    let c : Fin (m + 1) → Fin 5 := x.1.1.1
    let r : Fin (m + 1) → Fin 3 := x.1.1.2
    have hmin := rMin_spec (Nat.succ_pos m) r
    have hmax := rMax_spec (Nat.succ_pos m) r
    have hp : rMin r = p := x.2.1
    have hq : rMax r = q := x.2.2
    have hlow : ∀ j, 2 - p.val ≤ (x.1.1.1 j).val := by
      intro j
      rcases hmin.1 with ⟨i, hi⟩
      have h := x.1.2.2 i j
      rw [hp] at hi
      change (x.1.1.2 i) = p at hi
      rw [hi] at h
      dsimp [digitVal, colVal] at h
      have hb : -1 ≤ ((p : ℤ) - 1) + ((x.1.1.1 j : ℤ) - 2) ∧
          ((p : ℤ) - 1) + ((x.1.1.1 j : ℤ) - 2) ≤ 1 := by
        rcases h with h | h | h <;> omega
      omega
    have hhigh : ∀ j, (x.1.1.1 j).val ≤ 4 - q.val := by
      intro j
      rcases hmax.1 with ⟨i, hi⟩
      have h := x.1.2.2 i j
      rw [hq] at hi
      change (x.1.1.2 i) = q at hi
      rw [hi] at h
      dsimp [digitVal, colVal] at h
      have hb : -1 ≤ ((q : ℤ) - 1) + ((x.1.1.1 j : ℤ) - 2) ∧
          ((q : ℤ) - 1) + ((x.1.1.1 j : ℤ) - 2) ≤ 1 := by
        rcases h with h | h | h <;> omega
      omega
    refine (⟨c, x.1.2.1, ?_⟩, ⟨r, ?_, ?_, ?_⟩)
    · intro j
      change 2 - p.val ≤ (x.1.1.1 j).val ∧ (x.1.1.1 j).val ≤ 4 - q.val
      exact ⟨hlow j, hhigh j⟩
    · intro i
      constructor
      · rw [← hp]
        exact hmin.2 i
      · rw [← hq]
        exact hmax.2 i
    · rcases hmin.1 with ⟨i, hi⟩
      exact ⟨i, by rw [hp] at hi; exact hi⟩
    · rcases hmax.1 with ⟨i, hi⟩
      exact ⟨i, by rw [hq] at hi; exact hi⟩
  invFun cr := by
    rcases cr with ⟨c, r⟩
    refine ⟨⟨(c.1, r.1), ?_⟩, ?_⟩
    · constructor
      · exact c.2.1
      · intro i j
        have hr := r.2.1 i
        have hc := c.2.2 j
        dsimp [digitVal, colVal]
        have hr1 : p.val ≤ (r.1 i).val := hr.1
        have hr2 : (r.1 i).val ≤ q.val := hr.2
        have hc1 : 2 - p.val ≤ (c.1 j).val := hc.1
        have hc2 : (c.1 j).val ≤ 4 - q.val := hc.2
        have hlo : -1 ≤ ((r.1 i : ℤ) - 1) + ((c.1 j : ℤ) - 2) := by omega
        have hhi : ((r.1 i : ℤ) - 1) + ((c.1 j : ℤ) - 2) ≤ 1 := by omega
        interval_cases ((r.1 i : ℤ) - 1) + ((c.1 j : ℤ) - 2) <;> simp
    · constructor
      · exact rMin_eq_of_bounds r.1 p r.2.2.1 (fun i => (r.2.1 i).1)
      · exact rMax_eq_of_bounds r.1 q r.2.2.2 (fun i => (r.2.1 i).2)
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv cr := by
    rcases cr with ⟨c, r⟩
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl

lemma aux_pow_ineq (m : ℕ) : 4 * 2 ^ m ≤ 3 * 3 ^ m + 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [pow_succ, pow_succ]
      have hpos0 : 0 < 3 ^ m := pow_pos (by norm_num : (0 : ℕ) < 3) m
      have hpos : 1 ≤ 3 ^ m := by omega
      nlinarith [ih, hpos]

theorem putnam_1986_a4 (n : ℕ) (hn : 0 < n) :
    f n = 4 ^ n + 2 * 3 ^ n - 4 * 2 ^ n + 1 := by
  classical
  unfold f
  rw [Fintype.card_congr
    (Equiv.subtypeEquiv (Equiv.refl (Mat n)) (fun A => conditionB_iff_addSep A))]
  rw [Fintype.card_congr (paramEquiv n hn)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let g : Pairs m → Fin 3 × Fin 3 := fun x => (rMin x.1.2, rMax x.1.2)
  have hle_g : ∀ x : Pairs m, rMin x.1.2 ≤ rMax x.1.2 := by
    intro x
    rcases (rMin_spec (Nat.succ_pos m) x.1.2).1 with ⟨i, hi⟩
    rw [← hi]
    exact (rMax_spec (Nat.succ_pos m) x.1.2).2 i
  have hpart : Fintype.card (Pairs m) =
      ∑ pq : Fin 3 × Fin 3, Fintype.card {x : Pairs m // g x = pq} := by
    calc
      Fintype.card (Pairs m) =
          Fintype.card ((pq : Fin 3 × Fin 3) × {x : Pairs m // g x = pq}) := by
            exact (Fintype.card_congr (Equiv.sigmaFiberEquiv g)).symm
      _ = ∑ pq : Fin 3 × Fin 3, Fintype.card {x : Pairs m // g x = pq} := by
            simp [Fintype.card_sigma]
  rw [hpart]
  have hfiber : ∀ pq : Fin 3 × Fin 3,
      Fintype.card {x : Pairs m // g x = pq} =
        if pq.1 ≤ pq.2 then
          (3 - (pq.2.val - pq.1.val)) ^ m *
            (if pq.1 = pq.2 then 1 else
              (pq.2.val - pq.1.val + 1) ^ (m + 1) +
                (pq.2.val - pq.1.val - 1) ^ (m + 1) -
                  2 * (pq.2.val - pq.1.val) ^ (m + 1))
        else 0 := by
    intro pq
    by_cases hpq : pq.1 ≤ pq.2
    · rw [ite_eq_left hpq]
      have E : {x : Pairs m // g x = pq} ≃ Fiber m pq.1 pq.2 := by
        apply Equiv.subtypeEquiv (Equiv.refl _)
        intro x
        dsimp [g, Fiber]
        constructor
        · intro h
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        · intro h
          exact Prod.ext h.1 h.2
      rw [Fintype.card_congr E]
      rw [Fintype.card_congr (fiberEquiv m pq.1 pq.2)]
      rw [Fintype.card_prod]
      rw [card_cset m pq.1 pq.2 hpq, card_rset m pq.1 pq.2 hpq]
    · rw [ite_eq_right hpq]
      have hempty : IsEmpty {x : Pairs m // g x = pq} := ⟨fun x => by
        have h1 := congrArg Prod.fst x.2
        have h2 := congrArg Prod.snd x.2
        dsimp [g] at h1 h2
        have hle := hle_g x.1
        rw [h1, h2] at hle
        exact hpq hle⟩
      exact Fintype.card_eq_zero_iff.mpr hempty
  simp_rw [hfiber]
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three]
  have h1 : 2 ≤ 2 ^ m * 2 := by
    have hpos0 : 0 < 2 ^ m := pow_pos (by norm_num : (0 : ℕ) < 2) m
    have hpos : 1 ≤ 2 ^ m := by omega
    nlinarith
  have h2 : 4 * 2 ^ m ≤ 3 ^ m * 3 + 1 := by
    nlinarith [aux_pow_ineq m]
  have h3 : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by omega) m
  have h4 : 8 * 2 ^ m ≤ 3 ^ m * 6 + 4 ^ m * 4 := by
    nlinarith
  have h1' : 2 ≤ 2 ^ (m + 1) := by simpa [pow_succ] using h1
  have h2'' : 2 * 2 ^ (m + 1) ≤ 3 ^ (m + 1) + 1 := by
    simp only [pow_succ]
    nlinarith [aux_pow_ineq m]
  have h4'' : 4 * 2 ^ (m + 1) ≤ 4 ^ (m + 1) + 2 * 3 ^ (m + 1) := by
    simp only [pow_succ]
    nlinarith [h4]
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_sub h1', Nat.cast_sub h2'', Nat.cast_sub h4'']
  push_cast
  simp only [pow_succ]
  have hp : (2 : ℤ) ^ (m * 2) = (4 : ℤ) ^ m := by
    rw [show m * 2 = 2 * m by omega, pow_mul]
    norm_num
  ring_nf
  rw [hp]
  ring
