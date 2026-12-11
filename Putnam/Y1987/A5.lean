import Putnam.Common

/-!
# Putnam 1987 — A5

Statement:
  \item[A--5]
  Let
  \[
  \vec{G}(x,y) = \left( \frac{-y}{x^2+4y^2}, \frac{x}{x^2+4y^2},0
  \right).
  \]
  Prove or disprove that there is a vector-valued function
  \[
  \vec{F}(x,y,z) = (M(x,y,z), N(x,y,z), P(x,y,z))
  \]
  with the following properties:
  \begin{enumerate}
  \item[(i)] $M,N,P$ have continuous partial derivatives for all
  $(x,y,z) \neq (0,0,0)$;
  \item[(ii)] $\mathrm{Curl}\,\vec{F} = \vec{0}$ for all $(x,y,z) \neq (0,0,0)$;
  \item[(iii)] $\vec{F}(x,y,0) = \vec{G}(x,y)$.
  \end{enumerate}

Answer: disprove — no such `F` exists.

Formalization: `F : (Fin 3 → ℝ) → (Fin 3 → ℝ)`.  Condition (i) is
differentiability at every `p ≠ 0` together with continuity of
`fderiv ℝ F` on `{p | p ≠ 0}`; condition (ii) is the three equations
`∂x N = ∂y M`, `∂z M = ∂x P`, `∂y P = ∂z N`; condition (iii) is imposed for
`(x, y) ≠ (0, 0)`.

Proof outline: the circulation of `G` around the ellipse
`x = cos θ`, `y = sin θ / 2` is `π`.  But the circulation of a curl-free
field along a loop family `Γ s θ` is independent of `s`
(`putnam_1987_a5_aux4`): pointwise `∂s (F ⋅ ∂θΓ) = ∂θ (F ⋅ ∂sΓ)` since the
Jacobian of `F` is symmetric, and integrating over the rectangle and using
periodicity in `θ` gives `0`.  Lifting the ellipse to height `z = 1` and
then shrinking it there to a point shows the circulation is `0`,
a contradiction.
-/

open MeasureTheory

namespace Putnam.Y1987.A5

/-- Continuity of a `![f, g, h]`-valued map from componentwise continuity. -/
lemma putnam_1987_a5_aux1 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun a => ![f a, g a, h a] := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg
  · simpa using hh

/-- Derivative of a `![f, g, h]`-valued function, componentwise. -/
lemma putnam_1987_a5_aux2 {f g h : ℝ → ℝ} {f' g' h' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] x := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg
  · simpa using hh

/-- `Curl F = 0` at `p` says the Jacobian of `F` at `p` is symmetric, i.e.
the bilinear form `(u, v) ↦ ∑ i, (DF p u) i * v i` is symmetric. -/
lemma putnam_1987_a5_aux3 {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (h01 : (fderiv ℝ F p ![1, 0, 0]) 1 = (fderiv ℝ F p ![0, 1, 0]) 0)
    (h02 : (fderiv ℝ F p ![1, 0, 0]) 2 = (fderiv ℝ F p ![0, 0, 1]) 0)
    (h12 : (fderiv ℝ F p ![0, 1, 0]) 2 = (fderiv ℝ F p ![0, 0, 1]) 1)
    (u v : Fin 3 → ℝ) :
    (∑ i, (fderiv ℝ F p u) i * v i) = ∑ i, (fderiv ℝ F p v) i * u i := by
  set L := fderiv ℝ F p
  have hu : u = u 0 • ![1, 0, 0] + u 1 • ![0, 1, 0] + u 2 • ![0, 0, 1] := by
    funext i
    fin_cases i <;> simp
  have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
    funext i
    fin_cases i <;> simp
  have hLu : L u = u 0 • L ![1, 0, 0] + u 1 • L ![0, 1, 0] + u 2 • L ![0, 0, 1] := by
    rw [congrArg L hu, map_add, map_add, map_smul, map_smul, map_smul]
  have hLv : L v = v 0 • L ![1, 0, 0] + v 1 • L ![0, 1, 0] + v 2 • L ![0, 0, 1] := by
    rw [congrArg L hv, map_add, map_add, map_smul, map_smul, map_smul]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hLu, hLv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← h01, ← h02, ← h12]
  ring

/-- Circulation invariance: if `F` is curl-free off the origin (encoded by
`hsymm`) and `Γ s θ` is a family of loops (with `Γ` and `U` taking equal
values at `θ = 0` and `θ = 2π`) with `U = ∂s Γ`, `V = ∂θ Γ`,
`W = ∂s V = ∂θ U`, staying away from `0`, then the circulation
`∫ F(Γ s θ) ⋅ V s θ dθ` is independent of `s`. -/
lemma putnam_1987_a5_aux4 {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Γ U V W : ℝ → ℝ → (Fin 3 → ℝ)}
    (hFdiff : ∀ p, p ≠ 0 → DifferentiableAt ℝ F p)
    (hFderiv : ContinuousOn (fderiv ℝ F) {p | p ≠ 0})
    (hsymm : ∀ p, p ≠ 0 → ∀ u v,
      (∑ i, (fderiv ℝ F p u) i * v i) = ∑ i, (fderiv ℝ F p v) i * u i)
    (hΓne : ∀ s θ, Γ s θ ≠ 0)
    (hΓs : ∀ s θ, HasDerivAt (fun s' => Γ s' θ) (U s θ) s)
    (hΓθ : ∀ s θ, HasDerivAt (fun θ' => Γ s θ') (V s θ) θ)
    (hVs : ∀ s θ, HasDerivAt (fun s' => V s' θ) (W s θ) s)
    (hUθ : ∀ s θ, HasDerivAt (fun θ' => U s θ') (W s θ) θ)
    (hΓper : ∀ s, Γ s 0 = Γ s (2 * Real.pi))
    (hUper : ∀ s, U s 0 = U s (2 * Real.pi))
    (hΓcont : Continuous (Function.uncurry Γ))
    (hUcont : Continuous (Function.uncurry U))
    (hVcont : Continuous (Function.uncurry V))
    (hWcont : Continuous (Function.uncurry W))
    (s₁ s₂ : ℝ) :
    (∫ θ in (0)..(2 * Real.pi), ∑ i, F (Γ s₁ θ) i * V s₁ θ i)
      = ∫ θ in (0)..(2 * Real.pi), ∑ i, F (Γ s₂ θ) i * V s₂ θ i := by
  set α : ℝ → ℝ → ℝ := fun s θ => ∑ i, F (Γ s θ) i * V s θ i with hαdef
  set β : ℝ → ℝ → ℝ := fun s θ => ∑ i, F (Γ s θ) i * U s θ i with hβdef
  set D : ℝ → ℝ → ℝ := fun s θ =>
    (∑ i, (fderiv ℝ F (Γ s θ) (U s θ)) i * V s θ i)
      + ∑ i, F (Γ s θ) i * W s θ i with hDdef
  set D' : ℝ → ℝ → ℝ := fun s θ =>
    (∑ i, (fderiv ℝ F (Γ s θ) (V s θ)) i * U s θ i)
      + ∑ i, F (Γ s θ) i * W s θ i with hD'def
  have hDD' : ∀ s θ, D s θ = D' s θ := by
    intro s θ
    simp only [hDdef, hD'def]
    rw [hsymm (Γ s θ) (hΓne s θ) (U s θ) (V s θ)]
  have hFΓcont : Continuous fun q : ℝ × ℝ => F (Γ q.1 q.2) := by
    rw [continuous_iff_continuousAt]
    intro q
    have hg : ContinuousAt (Function.uncurry Γ) q := hΓcont.continuousAt
    have hf : ContinuousAt F (Function.uncurry Γ q) :=
      (hFdiff _ (hΓne q.1 q.2)).continuousAt
    exact hf.comp hg
  have hderivΓcont : Continuous fun q : ℝ × ℝ => fderiv ℝ F (Γ q.1 q.2) :=
    hFderiv.comp_continuous hΓcont fun q => hΓne q.1 q.2
  have hαcont : Continuous (Function.uncurry α) := by
    show Continuous fun q : ℝ × ℝ => ∑ i, F (Γ q.1 q.2) i * V q.1 q.2 i
    apply continuous_finsetSum
    intro i _
    apply Continuous.mul
    · exact (continuous_apply i).comp hFΓcont
    · exact (continuous_apply i).comp hVcont
  have hDcont : Continuous (Function.uncurry D) := by
    show Continuous fun q : ℝ × ℝ =>
      (∑ i, (fderiv ℝ F (Γ q.1 q.2) (U q.1 q.2)) i * V q.1 q.2 i)
        + ∑ i, F (Γ q.1 q.2) i * W q.1 q.2 i
    have ht1 : Continuous fun q : ℝ × ℝ =>
        ∑ i, (fderiv ℝ F (Γ q.1 q.2) (U q.1 q.2)) i * V q.1 q.2 i :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp (hderivΓcont.clm_apply hUcont)).mul
          ((continuous_apply i).comp hVcont)
    have ht2 : Continuous fun q : ℝ × ℝ =>
        ∑ i, F (Γ q.1 q.2) i * W q.1 q.2 i :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hFΓcont).mul ((continuous_apply i).comp hWcont)
    exact ht1.add ht2
  have hαderiv : ∀ s θ, HasDerivAt (fun s' => α s' θ) (D s θ) s := by
    intro s θ
    have hcomp := (hFdiff _ (hΓne s θ)).hasFDerivAt.comp_hasDerivAt s (hΓs s θ)
    have hterm : ∀ i, HasDerivAt (fun s' => F (Γ s' θ) i * V s' θ i)
        ((fderiv ℝ F (Γ s θ) (U s θ)) i * V s θ i + F (Γ s θ) i * W s θ i) s := by
      intro i
      have hFi := (hasDerivAt_pi.mp hcomp) i
      have hVi := (hasDerivAt_pi.mp (hVs s θ)) i
      exact hFi.mul hVi
    have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ => hterm i)
    convert hsum using 1
    · funext s'
      simp [hαdef, Finset.sum_apply]
    · simp [hDdef, Finset.sum_add_distrib]
  have hβderiv : ∀ s θ, HasDerivAt (fun θ' => β s θ') (D s θ) θ := by
    intro s θ
    have hcomp := (hFdiff _ (hΓne s θ)).hasFDerivAt.comp_hasDerivAt θ (hΓθ s θ)
    have hterm : ∀ i, HasDerivAt (fun θ' => F (Γ s θ') i * U s θ' i)
        ((fderiv ℝ F (Γ s θ) (V s θ)) i * U s θ i + F (Γ s θ) i * W s θ i) θ := by
      intro i
      have hFi := (hasDerivAt_pi.mp hcomp) i
      have hUi := (hasDerivAt_pi.mp (hUθ s θ)) i
      exact hFi.mul hUi
    have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ => hterm i)
    have hβD' : HasDerivAt (fun θ' => β s θ') (D' s θ) θ := by
      convert hsum using 1
      · funext θ'
        simp [hβdef, Finset.sum_apply]
      · simp [hD'def, Finset.sum_add_distrib]
    rw [hDD' s θ]
    exact hβD'
  -- slices are continuous, hence interval integrable
  have hαcontθ : ∀ s, Continuous fun θ => α s θ := by
    intro s
    have h1 : Continuous fun θ => Function.uncurry α (s, θ) :=
      hαcont.comp (continuous_const.prodMk continuous_id)
    simpa only [Function.uncurry_apply_pair] using h1
  have hDcontθ : ∀ s, Continuous fun θ => D s θ := by
    intro s
    have h1 : Continuous fun θ => Function.uncurry D (s, θ) :=
      hDcont.comp (continuous_const.prodMk continuous_id)
    simpa only [Function.uncurry_apply_pair] using h1
  have hDconts : ∀ θ, Continuous fun s => D s θ := by
    intro θ
    have h1 : Continuous fun s => Function.uncurry D (s, θ) :=
      hDcont.comp (continuous_id.prodMk continuous_const)
    simpa only [Function.uncurry_apply_pair] using h1
  have hDrect : IntegrableOn (Function.uncurry D)
      (Set.uIoc s₁ s₂ ×ˢ Set.uIoc 0 (2 * Real.pi)) volume := by
    have hcompactInt : IntegrableOn (Function.uncurry D)
        (Set.uIcc s₁ s₂ ×ˢ Set.uIcc 0 (2 * Real.pi)) volume :=
      ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
        hDcont.continuousOn
    exact hcompactInt.mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hβper : ∀ s, β s (2 * Real.pi) = β s 0 := by
    intro s
    show (∑ i, F (Γ s (2 * Real.pi)) i * U s (2 * Real.pi) i)
      = ∑ i, F (Γ s 0) i * U s 0 i
    rw [← hΓper s, ← hUper s]
  have hCeq : (∫ θ in (0)..(2 * Real.pi), α s₂ θ)
      - (∫ θ in (0)..(2 * Real.pi), α s₁ θ) = 0 := by
    calc (∫ θ in (0)..(2 * Real.pi), α s₂ θ)
          - (∫ θ in (0)..(2 * Real.pi), α s₁ θ)
        = ∫ θ in (0)..(2 * Real.pi), (α s₂ θ - α s₁ θ) :=
          (intervalIntegral.integral_sub ((hαcontθ s₂).intervalIntegrable _ _)
            ((hαcontθ s₁).intervalIntegrable _ _)).symm
      _ = ∫ θ in (0)..(2 * Real.pi), ∫ s in s₁..s₂, D s θ := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ => hαderiv s θ) ((hDconts θ).intervalIntegrable _ _)).symm
      _ = ∫ s in s₁..s₂, ∫ θ in (0)..(2 * Real.pi), D s θ :=
          (intervalIntegral_intervalIntegral_swap hDrect).symm
      _ = ∫ s in s₁..s₂, (β s (2 * Real.pi) - β s 0) := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun θ _ => hβderiv s θ) ((hDcontθ s).intervalIntegrable _ _)
      _ = ∫ s in s₁..s₂, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          simp [hβper s]
      _ = 0 := by simp
  show (∫ θ in (0)..(2 * Real.pi), α s₁ θ) = ∫ θ in (0)..(2 * Real.pi), α s₂ θ
  exact (sub_eq_zero.mp hCeq).symm

theorem putnam_1987_a5 :
    ¬ ∃ F : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      (∀ p, p ≠ 0 → DifferentiableAt ℝ F p) ∧
      ContinuousOn (fderiv ℝ F) {p | p ≠ 0} ∧
      (∀ p, p ≠ 0 →
        (fderiv ℝ F p ![1, 0, 0]) 1 = (fderiv ℝ F p ![0, 1, 0]) 0 ∧
        (fderiv ℝ F p ![1, 0, 0]) 2 = (fderiv ℝ F p ![0, 0, 1]) 0 ∧
        (fderiv ℝ F p ![0, 1, 0]) 2 = (fderiv ℝ F p ![0, 0, 1]) 1) ∧
      (∀ x y, (x, y) ≠ (0, 0) →
        F ![x, y, 0] = ![-y / (x ^ 2 + 4 * y ^ 2), x / (x ^ 2 + 4 * y ^ 2), 0]) := by
  rintro ⟨F, hdiff, hderivcont, hcurl, hb⟩
  have hsymm : ∀ p, p ≠ 0 → ∀ u v,
      (∑ i, (fderiv ℝ F p u) i * v i) = ∑ i, (fderiv ℝ F p v) i * u i := by
    intro p hp u v
    obtain ⟨h01, h02, h12⟩ := hcurl p hp
    exact putnam_1987_a5_aux3 h01 h02 h12 u v
  -- The lifted ellipse `Γ a θ = ![cos θ, sin θ / 2, a]`.
  have hlift_ne : ∀ a θ, ![Real.cos θ, Real.sin θ / 2, a] ≠ 0 := by
    intro a θ h
    have hc : Real.cos θ = 0 := by
      have h0 := congrFun h 0
      simpa using h0
    have hs : Real.sin θ = 0 := by
      have h1 := congrFun h 1
      have h1' : Real.sin θ / 2 = 0 := by simpa using h1
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    simp [hc, hs] at hsc
  have hlift_Γs : ∀ a θ, HasDerivAt (fun a' => ![Real.cos θ, Real.sin θ / 2, a'])
      ![0, 0, 1] a := by
    intro a θ
    apply putnam_1987_a5_aux2
    · exact hasDerivAt_const a _
    · exact hasDerivAt_const a _
    · exact hasDerivAt_id' a
  have hlift_Γθ : ∀ a θ, HasDerivAt (fun θ' => ![Real.cos θ', Real.sin θ' / 2, a])
      ![-Real.sin θ, Real.cos θ / 2, 0] θ := by
    intro a θ
    apply putnam_1987_a5_aux2
    · exact Real.hasDerivAt_cos θ
    · exact (Real.hasDerivAt_sin θ).div_const _
    · exact hasDerivAt_const θ _
  have hlift_Vs : ∀ a θ, HasDerivAt (fun _ : ℝ => ![-Real.sin θ, Real.cos θ / 2, 0])
      (0 : Fin 3 → ℝ) a := by
    intro a θ
    exact hasDerivAt_const a _
  have hlift_Uθ : ∀ (a θ : ℝ), HasDerivAt (fun _ : ℝ => ![0, 0, 1])
      (0 : Fin 3 → ℝ) θ := by
    intro a θ
    exact hasDerivAt_const θ _
  have hlift_Γper : ∀ a, ![Real.cos 0, Real.sin 0 / 2, a]
      = ![Real.cos (2 * Real.pi), Real.sin (2 * Real.pi) / 2, a] := by
    intro a
    simp [Real.cos_two_pi, Real.sin_two_pi]
  have hlift_Uper : ∀ (a : ℝ), (![0, 0, 1] : Fin 3 → ℝ) = ![0, 0, 1] := fun _ => rfl
  have hlift_Γcont : Continuous (Function.uncurry
      fun a θ => ![Real.cos θ, Real.sin θ / 2, a]) := by
    apply putnam_1987_a5_aux1
    · exact Real.continuous_cos.comp continuous_snd
    · exact (Real.continuous_sin.comp continuous_snd).div_const _
    · exact continuous_fst
  have hlift_Ucont : Continuous (Function.uncurry fun (_ _ : ℝ) => (![0, 0, 1] : Fin 3 → ℝ)) :=
    continuous_const
  have hlift_Vcont : Continuous (Function.uncurry
      fun (_ : ℝ) θ => ![-Real.sin θ, Real.cos θ / 2, 0]) := by
    apply putnam_1987_a5_aux1
    · exact (Real.continuous_sin.comp continuous_snd).neg
    · exact (Real.continuous_cos.comp continuous_snd).div_const _
    · exact continuous_const
  have hlift_Wcont : Continuous (Function.uncurry fun (_ _ : ℝ) => (0 : Fin 3 → ℝ)) :=
    continuous_const
  have hlift := putnam_1987_a5_aux4 (F := F)
    (Γ := fun a θ => ![Real.cos θ, Real.sin θ / 2, a])
    (U := fun (_ _ : ℝ) => ![0, 0, 1])
    (V := fun (_ : ℝ) θ => ![-Real.sin θ, Real.cos θ / 2, 0])
    (W := fun (_ _ : ℝ) => (0 : Fin 3 → ℝ))
    hdiff hderivcont hsymm hlift_ne hlift_Γs hlift_Γθ hlift_Vs hlift_Uθ
    hlift_Γper hlift_Uper hlift_Γcont hlift_Ucont hlift_Vcont hlift_Wcont 0 1
  -- The shrinking ellipse `Γ r θ = ![r cos θ, r sin θ / 2, 1]` at height `1`.
  have hscale_ne : ∀ r θ, ![r * Real.cos θ, r * (Real.sin θ / 2), 1] ≠ 0 := by
    intro r θ h
    have h2 := congrFun h 2
    simp at h2
  have hscale_Γs : ∀ r θ, HasDerivAt
      (fun r' => ![r' * Real.cos θ, r' * (Real.sin θ / 2), 1])
      ![Real.cos θ, Real.sin θ / 2, 0] r := by
    intro r θ
    apply putnam_1987_a5_aux2
    · simpa using (hasDerivAt_id' r).mul_const (Real.cos θ)
    · simpa using (hasDerivAt_id' r).mul_const (Real.sin θ / 2)
    · exact hasDerivAt_const r _
  have hscale_Γθ : ∀ r θ, HasDerivAt
      (fun θ' => ![r * Real.cos θ', r * (Real.sin θ' / 2), 1])
      ![-(r * Real.sin θ), r * (Real.cos θ / 2), 0] θ := by
    intro r θ
    apply putnam_1987_a5_aux2
    · simpa using (Real.hasDerivAt_cos θ).const_mul r
    · simpa using ((Real.hasDerivAt_sin θ).div_const 2).const_mul r
    · exact hasDerivAt_const θ _
  have hscale_Vs : ∀ r θ, HasDerivAt
      (fun r' => ![-(r' * Real.sin θ), r' * (Real.cos θ / 2), 0])
      ![-Real.sin θ, Real.cos θ / 2, 0] r := by
    intro r θ
    apply putnam_1987_a5_aux2
    · convert (((hasDerivAt_id' r).mul_const (Real.sin θ)).neg) using 1
      simp
    · simpa using (hasDerivAt_id' r).mul_const (Real.cos θ / 2)
    · exact hasDerivAt_const r _
  have hscale_Uθ : ∀ (r θ : ℝ), HasDerivAt (fun θ' => ![Real.cos θ', Real.sin θ' / 2, 0])
      ![-Real.sin θ, Real.cos θ / 2, 0] θ := by
    intro r θ
    apply putnam_1987_a5_aux2
    · exact Real.hasDerivAt_cos θ
    · exact (Real.hasDerivAt_sin θ).div_const _
    · exact hasDerivAt_const θ _
  have hscale_Γper : ∀ r, ![r * Real.cos 0, r * (Real.sin 0 / 2), 1]
      = ![r * Real.cos (2 * Real.pi), r * (Real.sin (2 * Real.pi) / 2), 1] := by
    intro r
    simp [Real.cos_two_pi, Real.sin_two_pi]
  have hscale_Uper : ∀ (r : ℝ), ![Real.cos 0, Real.sin 0 / 2, 0]
      = ![Real.cos (2 * Real.pi), Real.sin (2 * Real.pi) / 2, 0] := by
    intro r
    simp [Real.cos_two_pi, Real.sin_two_pi]
  have hscale_Γcont : Continuous (Function.uncurry
      fun r θ => ![r * Real.cos θ, r * (Real.sin θ / 2), 1]) := by
    apply putnam_1987_a5_aux1
    · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
    · exact continuous_fst.mul
        ((Real.continuous_sin.comp continuous_snd).div_const _)
    · exact continuous_const
  have hscale_Ucont : Continuous (Function.uncurry
      fun (_ : ℝ) θ => ![Real.cos θ, Real.sin θ / 2, 0]) := by
    apply putnam_1987_a5_aux1
    · exact Real.continuous_cos.comp continuous_snd
    · exact (Real.continuous_sin.comp continuous_snd).div_const _
    · exact continuous_const
  have hscale_Vcont : Continuous (Function.uncurry
      fun r θ => ![-(r * Real.sin θ), r * (Real.cos θ / 2), 0]) := by
    apply putnam_1987_a5_aux1
    · exact (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).neg
    · exact continuous_fst.mul ((Real.continuous_cos.comp continuous_snd).div_const _)
    · exact continuous_const
  have hscale_Wcont : Continuous (Function.uncurry
      fun (_ : ℝ) θ => ![-Real.sin θ, Real.cos θ / 2, 0]) := by
    apply putnam_1987_a5_aux1
    · exact (Real.continuous_sin.comp continuous_snd).neg
    · exact (Real.continuous_cos.comp continuous_snd).div_const _
    · exact continuous_const
  have hscale := putnam_1987_a5_aux4 (F := F)
    (Γ := fun r θ => ![r * Real.cos θ, r * (Real.sin θ / 2), 1])
    (U := fun (_ : ℝ) θ => ![Real.cos θ, Real.sin θ / 2, 0])
    (V := fun r θ => ![-(r * Real.sin θ), r * (Real.cos θ / 2), 0])
    (W := fun (_ : ℝ) θ => ![-Real.sin θ, Real.cos θ / 2, 0])
    hdiff hderivcont hsymm hscale_ne hscale_Γs hscale_Γθ hscale_Vs hscale_Uθ
    hscale_Γper hscale_Uper hscale_Γcont hscale_Ucont hscale_Vcont hscale_Wcont 0 1
  -- The circulation at height `0` is `π`, computed from `F = G` there.
  have hC0 : (∫ θ in (0)..(2 * Real.pi),
        ∑ i, F ![Real.cos θ, Real.sin θ / 2, 0] i * ![-Real.sin θ, Real.cos θ / 2, 0] i)
      = Real.pi := by
    have hinteq : ∀ θ, (∑ i, F ![Real.cos θ, Real.sin θ / 2, 0] i
        * ![-Real.sin θ, Real.cos θ / 2, 0] i) = 1 / 2 := by
      intro θ
      have hne : (Real.cos θ, Real.sin θ / 2) ≠ (0, 0) := by
        intro h
        have hc : Real.cos θ = 0 := congrArg Prod.fst h
        have hs : Real.sin θ / 2 = 0 := congrArg Prod.snd h
        have hs' : Real.sin θ = 0 := by linarith
        have hsc := Real.sin_sq_add_cos_sq θ
        simp [hc, hs'] at hsc
      have hF := hb (Real.cos θ) (Real.sin θ / 2) hne
      have hden : Real.cos θ ^ 2 + 4 * (Real.sin θ / 2) ^ 2 = 1 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        linarith
      rw [Fin.sum_univ_three, hF, hden]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      have hsc := Real.sin_sq_add_cos_sq θ
      field_simp
      linarith [hsc]
    calc (∫ θ in (0)..(2 * Real.pi),
          ∑ i, F ![Real.cos θ, Real.sin θ / 2, 0] i * ![-Real.sin θ, Real.cos θ / 2, 0] i)
        = ∫ _θ in (0)..(2 * Real.pi), (1 / 2 : ℝ) :=
          intervalIntegral.integral_congr fun θ _ => hinteq θ
      _ = Real.pi := by simp; ring
  -- The circulation of the shrinking family at `r = 0` is `0`.
  have hCscale0 : (∫ θ in (0)..(2 * Real.pi),
        ∑ i, F ![0 * Real.cos θ, 0 * (Real.sin θ / 2), 1] i
          * ![-(0 * Real.sin θ), 0 * (Real.cos θ / 2), 0] i) = 0 := by
    have hinteq : ∀ θ, (∑ i, F ![0 * Real.cos θ, 0 * (Real.sin θ / 2), 1] i
        * ![-(0 * Real.sin θ), 0 * (Real.cos θ / 2), 0] i) = 0 := by
      intro θ
      simp [Fin.sum_univ_three]
    calc (∫ θ in (0)..(2 * Real.pi),
          ∑ i, F ![0 * Real.cos θ, 0 * (Real.sin θ / 2), 1] i
            * ![-(0 * Real.sin θ), 0 * (Real.cos θ / 2), 0] i)
        = ∫ _θ in (0)..(2 * Real.pi), (0 : ℝ) :=
          intervalIntegral.integral_congr fun θ _ => hinteq θ
      _ = 0 := by simp
  -- The two families agree at height `1`, radius `1`.
  have h1eq : (∫ θ in (0)..(2 * Real.pi),
        ∑ i, F ![Real.cos θ, Real.sin θ / 2, 1] i * ![-Real.sin θ, Real.cos θ / 2, 0] i)
      = ∫ θ in (0)..(2 * Real.pi),
        ∑ i, F ![1 * Real.cos θ, 1 * (Real.sin θ / 2), 1] i
          * ![-(1 * Real.sin θ), 1 * (Real.cos θ / 2), 0] i := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp
  have hpi0 : Real.pi = 0 := by
    calc Real.pi = ∫ θ in (0)..(2 * Real.pi),
          ∑ i, F ![Real.cos θ, Real.sin θ / 2, 0] i
            * ![-Real.sin θ, Real.cos θ / 2, 0] i := hC0.symm
      _ = ∫ θ in (0)..(2 * Real.pi),
          ∑ i, F ![Real.cos θ, Real.sin θ / 2, 1] i
            * ![-Real.sin θ, Real.cos θ / 2, 0] i := hlift
      _ = ∫ θ in (0)..(2 * Real.pi),
          ∑ i, F ![1 * Real.cos θ, 1 * (Real.sin θ / 2), 1] i
            * ![-(1 * Real.sin θ), 1 * (Real.cos θ / 2), 0] i := h1eq
      _ = ∫ θ in (0)..(2 * Real.pi),
          ∑ i, F ![0 * Real.cos θ, 0 * (Real.sin θ / 2), 1] i
            * ![-(0 * Real.sin θ), 0 * (Real.cos θ / 2), 0] i := hscale.symm
      _ = 0 := hCscale0
  exact Real.pi_pos.ne' hpi0

end Putnam.Y1987.A5
