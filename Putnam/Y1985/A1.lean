import Putnam.Common

/-!
# Putnam 1985 — A1

Statement:
  Determine, with proof, the number of ordered triples $(A_1, A_2, A_3)$
  of sets which have the property that
  \begin{enumerate}
  \item[(i)] $A_1 \cup A_2 \cup A_3 = \{1,2,3,4,5,6,7,8,9,10\}$, and
  \item[(ii)] $A_1 \cap A_2 \cap A_3 = \emptyset$.
  \end{enumerate}
  Express your answer in the form $2^a 3^b 5^c 7^d$, where $a,b,c,d$
  are nonnegative integers.

Source: Provided by user

The answer is $2^{10} 3^{10}$ (i.e. $a = 10$, $b = 10$, $c = d = 0$).
The universe $\{1,\dots,10\}$ is modelled by `Fin 10` and the index set
$\{1,2,3\}$ by `Fin 3`, which preserves the cardinality being counted.
-/

namespace Putnam.Y1985.A1

/-- The universe `{1,...,10}` (up to a relabelling). -/
abbrev putnam_1985_a1_U := Fin 10

/-- The index set `{1,2,3}` of the three sets. -/
abbrev putnam_1985_a1_I := Fin 3

/-- Ordered triples of subsets satisfying conditions (i) and (ii). -/
abbrev putnam_1985_a1_Good :=
  { T : putnam_1985_a1_I → Set putnam_1985_a1_U //
    (⋃ i, T i) = Set.univ ∧ (⋂ i, T i) = ∅ }

/-- The six membership patterns: nonempty proper subsets of the index set. -/
abbrev putnam_1985_a1_Pattern :=
  { s : Set putnam_1985_a1_I // s.Nonempty ∧ s ≠ Set.univ }

/-- Finset version of the pattern type, used only to compute its cardinality. -/
abbrev putnam_1985_a1_PatternFin :=
  { s : Finset putnam_1985_a1_I // s.Nonempty ∧ s ≠ Finset.univ }

/-- `Set` and `Finset` patterns are equivalent on the finite index set. -/
noncomputable def putnam_1985_a1_patternEquivFin :
    putnam_1985_a1_Pattern ≃ putnam_1985_a1_PatternFin := by
  classical
  refine
    { toFun := fun s => ⟨s.1.toFinset, ?_⟩
      invFun := fun s => ⟨(s.1 : Set putnam_1985_a1_I), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · constructor
    · exact Set.toFinset_nonempty.mpr s.2.1
    · intro h
      apply s.2.2
      ext i
      rw [← Set.mem_toFinset]
      rw [h]
      simp
  · constructor
    · exact Finset.coe_nonempty.mpr s.2.1
    · intro h
      exact s.2.2 (Finset.coe_eq_univ.mp h)
  · intro s
    apply Subtype.ext
    exact Set.coe_toFinset s.1
  · intro s
    apply Subtype.ext
    ext i
    simp

/-- There are exactly six admissible membership patterns. -/
lemma putnam_1985_a1_card_pattern : Nat.card putnam_1985_a1_Pattern = 6 := by
  rw [Nat.card_congr putnam_1985_a1_patternEquivFin]
  rw [Nat.card_eq_fintype_card]
  decide

/-- The set of indices `i` for which `x` lies in `T i`. Condition (i) makes it
    nonempty and condition (ii) makes it a proper subset. -/
def putnam_1985_a1_patternOf (T : putnam_1985_a1_Good) (x : putnam_1985_a1_U) :
    putnam_1985_a1_Pattern :=
  ⟨{ i : putnam_1985_a1_I | x ∈ T.1 i }, by
    constructor
    · have hx : x ∈ (⋃ i, T.1 i) := by rw [T.2.1]; trivial
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact ⟨i, hi⟩
    · intro h
      have hxnot : x ∉ (⋂ i, T.1 i) := by rw [T.2.2]; simp
      apply hxnot
      rw [Set.mem_iInter]
      intro i
      have : i ∈ ({ j : putnam_1985_a1_I | x ∈ T.1 j } : Set putnam_1985_a1_I) := by
        rw [h]
        trivial
      exact this
  ⟩

/-- Reconstruct the `i`-th set from a function assigning a pattern to each element. -/
def putnam_1985_a1_tripleOf (f : putnam_1985_a1_U → putnam_1985_a1_Pattern) :
    putnam_1985_a1_I → Set putnam_1985_a1_U :=
  fun i => { x | i ∈ (f x).1 }

/-- The reconstructed triple satisfies (i) and (ii) because each pattern is
    nonempty and proper. -/
def putnam_1985_a1_tripleOfGood (f : putnam_1985_a1_U → putnam_1985_a1_Pattern) :
    putnam_1985_a1_Good :=
  ⟨putnam_1985_a1_tripleOf f, by
    constructor
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases (f x).2.1 with ⟨i, hi⟩
      exact ⟨i, hi⟩
    · ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hxall
      apply (f x).2.2
      ext i
      simp only [Set.mem_univ, iff_true]
      exact hxall i
  ⟩

/-- Good triples are in bijection with functions `Fin 10 → Pattern`. -/
def putnam_1985_a1_goodEquiv :
    putnam_1985_a1_Good ≃ (putnam_1985_a1_U → putnam_1985_a1_Pattern) where
  toFun T x := putnam_1985_a1_patternOf T x
  invFun f := putnam_1985_a1_tripleOfGood f
  left_inv T := by
    apply Subtype.ext
    funext i
    ext x
    rfl
  right_inv f := by
    funext x
    apply Subtype.ext
    ext i
    rfl

theorem putnam_1985_a1 :
    Nat.card putnam_1985_a1_Good = 2^10 * 3^10 * 5^0 * 7^0 := by
  rw [Nat.card_congr putnam_1985_a1_goodEquiv]
  rw [Nat.card_fun]
  rw [putnam_1985_a1_card_pattern]
  norm_num

end Putnam.Y1985.A1
