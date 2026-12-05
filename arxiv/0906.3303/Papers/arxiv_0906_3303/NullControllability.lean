module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shklyar, "On Zero Controllability of
   Evolution Equations", arXiv:0906.3303 (v1), https://arxiv.org/abs/0906.3303v1. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0906_3303.MomentReduction

/-!
# Spectral Criteria for Exact Null-Controllability

Spectral criteria for exact null-controllability of single-input extrapolated evolution equations
in terms of minimality and strong minimality of the exponential moment family
`{τ ↦ exp (-λ_j τ) b_j}_{j ∈ ℕ}` in `L²([0, t₁ - T], ℂ)`, formalizing Section 3 of B. Shklyar,
*"On Zero Controllability of Evolution Equations"* (`arXiv:0906.3303v1`).

## Main declarations

- **General biorthogonal eigenbases**:
  `Papers.arxiv_0906_3303.theorem3_1_necessary`,
  `Papers.arxiv_0906_3303.extrapDualPairing_ne_zero_of_isExactNullControllable`,
  `Papers.arxiv_0906_3303.theorem3_1_sufficient`,
  `Papers.arxiv_0906_3303.theorem3_1`.
- **Strongly minimal eigenvector families**:
  `Papers.arxiv_0906_3303.theorem3_2_necessary`,
  `Papers.arxiv_0906_3303.theorem3_2_sufficient`,
  `Papers.arxiv_0906_3303.theorem3_2`.
- **Riesz-basis eigenvector families & weighted exponential stability**:
  `Papers.arxiv_0906_3303.hasUniformEigenvectorExpansion_zero_of_isRieszBasis`,
  `Papers.arxiv_0906_3303.theorem3_3`,
  `Papers.arxiv_0906_3303.theorem3_3_zero`,
  `Papers.arxiv_0906_3303.lemma3_1`.

## Source correspondence

From `main.tex` (`arXiv:0906.3303v1`, Section 3, `main.tex:455-648`):

- Theorem 3.1 (eqs. `(3.1)`–`(3.3)`, `main.tex:455-505`): `theorem3_1_necessary`,
  `theorem3_1_sufficient`, `theorem3_1`.
- Theorem 3.2 (eqs. `(3.4)`–`(3.6)`, `main.tex:516-560`): `theorem3_2_necessary`,
  `theorem3_2_sufficient`, `theorem3_2`.
- Riesz-basis `T = 0` expansion (`main.tex:570-572, 942-943`):
  `hasUniformEigenvectorExpansion_zero_of_isRieszBasis`.
- Theorem 3.3 (eq. `(3.7)`, `main.tex:574-610`): `theorem3_3`, `theorem3_3_zero`.
- Necessary input nonvanishing (`main.tex:611-612`):
  `extrapDualPairing_ne_zero_of_isExactNullControllable`.
- Lemma 3.1 (eqs. `(3.8)`–`(3.11)`, `main.tex:614-648`): `lemma3_1`.

## Formalization notes

In the proof of Lemma 3.1 (`main.tex:644-647`, eq. `(3.11)`), the Riesz–Fischer lower bound
constant is written as `γ = α β > 0` instead of `γ = α β² > 0` after squaring `|b_n| ≥ β > 0`;
positivity of the lower bound and the statement of Lemma 3.1 are unaffected. See
`Papers/arxiv_0906_3303/README.md` (`## Formalization Notes`).
-/

open scoped BigOperators ENNReal InnerProductSpace Topology
open MeasureTheory Filter OperatorSemigroup TauCeti.Semigroups

namespace Papers.arxiv_0906_3303

@[expose] public section

/-! ### Biorthogonality and Theorem 3.1 (`main.tex:455-505`) -/

section Theorem31

private lemma isMinimalFamily_of_biorthogonal_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v w : ℕ → H}
    (hbio : ∀ j k : ℕ, ⟪v j, w k⟫_ℂ = if j = k then 1 else 0) :
    InnerProductSpace.IsMinimalFamily ℂ v := by
  refine InnerProductSpace.isMinimalFamily_iff.mpr fun k hvk ↦ ?_
  let f : H →L[ℂ] ℂ := innerSL ℂ (w k)
  have hspan_zero : ∀ y ∈ Submodule.span ℂ (v '' {j : ℕ | j ≠ k}), f y = 0 := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦ f y = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, hj, rfl⟩
      have hjk : j ≠ k := hj
      change ⟪w k, v j⟫_ℂ = 0
      rw [← inner_conj_symm, hbio j k]
      simp [hjk]
    · exact map_zero f
    · intro x z _ _ hx hz
      rw [map_add, hx, hz, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_zero]
  have hcl_sub : closure (Submodule.span ℂ (v '' {j : ℕ | j ≠ k}) : Set H) ⊆ {y : H | f y = 0} :=
    closure_minimal (fun y hy ↦ hspan_zero y hy) (isClosed_eq f.continuous continuous_const)
  have hfk_zero : f (v k) = 0 := hcl_sub hvk
  have hfk_one : f (v k) = 1 := by
    change ⟪w k, v k⟫_ℂ = 1
    rw [← inner_conj_symm, hbio k k]
    simp
  exact one_ne_zero (hfk_one.symm.trans hfk_zero)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- If the single-input evolution equation `x'(t) = A x(t) + b u(t)` is exact null-controllable
on `[0, t₁]` (`0 ≤ T < t₁`) by controls vanishing after `t₁ - T`, and `(φ, ψ)` is a biorthogonal
eigenvector pair, then the exponential moment sequence
`{τ ↦ exp (-lam j * τ) * extrapDualPairing (ψ j) b}_{j ∈ ℕ}` is minimal in
`L²([0, t₁ - T], ℂ)`. -/
theorem theorem3_1_necessary (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    {T t₁ : ℝ} (hT : 0 ≤ T) (ht1 : T < t₁)
    (hctrl : IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T)) :
    InnerProductSpace.IsMinimalFamily ℂ
      (fun j : ℕ ↦
        expMomentVec (t₁ - T) (lam j)
          (ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b)) := by
  classical
  have hexists : ∀ k : ℕ, ∃ uLp : Lp ℂ 2 (volume.restrict (Set.Icc 0 (t₁ - T))),
      ∀ j : ℕ,
        ⟪(ψ j : X), φ k⟫_ℂ =
          - ∫ τ in Set.Icc 0 (t₁ - T),
            Complex.exp (-lam j * (τ : ℂ)) *
              ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b * uLp τ :=
    fun k ↦ theorem2_1_necessary S hS b hψ hT ht1 hctrl (φ k)
  choose uLp huLp using hexists
  rw [← isMinimalFamily_conjLp_iff]
  refine isMinimalFamily_of_biorthogonal_left (w := fun k ↦ -uLp k) fun j k ↦ ?_
  rw [inner_neg_right, inner_conjLp_expMomentVec_eq_integral, ← huLp k j, hbio j k]

/-- Exact null-controllability on `[0, t₁]` (`0 ≤ T < t₁`) by controls vanishing after `t₁ - T`
under a biorthogonal eigenvector pair `(φ, ψ)` forces every Fourier input coefficient
`extrapDualPairing S hS (ψ j) b` to be nonzero. -/
theorem extrapDualPairing_ne_zero_of_isExactNullControllable (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    {T t₁ : ℝ} (hT : 0 ≤ T) (ht1 : T < t₁)
    (hctrl : IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T)) (j : ℕ) :
    ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b ≠ 0 := by
  have hmin := theorem3_1_necessary S hS b hψ hbio hT ht1 hctrl
  intro hzero
  have hv_zero :
      expMomentVec (t₁ - T) (lam j)
        (ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b) = 0 := by
    rw [← smul_expMomentVec_one, hzero, zero_smul]
  exact hmin.ne_zero j hv_zero

/-- If `B = (· • b)` is admissible, `(φ, ψ)` satisfies the uniform eigenvector expansion
assumption on `(T, ∞)`, the exponential moment sequence
`{τ ↦ exp (-lam j * τ) * extrapDualPairing (ψ j) b}_{j ∈ ℕ}` is strongly minimal in
`L²([0, t₁ - T], ℂ)`, and `∑_j ‖⟪ψ_j, x₀⟫‖² < ∞` for every initial state `x₀ ∈ X`, then the
single-input evolution equation is exact null-controllable on `[0, t₁]` (`T < t₁`) by controls
vanishing after `t₁ - T`. -/
theorem theorem3_1_sufficient (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    {T t₁ : ℝ} (ht1 : T < t₁)
    (hexp : HasUniformEigenvectorExpansion S T lam φ)
    (hadm : IsAdmissibleControl S hS (oneInputOperator S hS b))
    (hstrong : InnerProductSpace.IsStronglyMinimal ℂ
      (fun j : ℕ ↦
        expMomentVec (t₁ - T) (lam j)
          (ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b)))
    (hsq : ∀ x₀ : X, Summable (fun j : ℕ ↦ ‖⟪(ψ j : X), x₀⟫_ℂ‖ ^ 2)) :
    IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T) := by
  refine theorem2_1_sufficient S hS b hψ hbio ht1 hexp hadm fun x₀ ↦ ?_
  exact (isStronglyMinimal_expMomentVec_iff_neg_integral_moment (t₁ - T) lam
    (fun j ↦ ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b)).mp
    hstrong (fun j ↦ ⟪(ψ j : X), x₀⟫_ℂ) (hsq x₀)

/-- Necessary and sufficient spectral conditions for exact null-controllability of the
single-input extrapolated evolution equation on `[0, t₁]` (`T < t₁`) by controls vanishing after
`t₁ - T`: minimality of `{τ ↦ exp (-lam j * τ) * extrapDualPairing (ψ j) b}_{j ∈ ℕ}` is
necessary, while strong minimality together with `∀ x₀, Summable (fun j ↦ ‖⟪ψ_j, x₀⟫‖²)` is
sufficient. -/
theorem theorem3_1 (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    {T t₁ : ℝ} (ht1 : T < t₁)
    (hexp : HasUniformEigenvectorExpansion S T lam φ)
    (hadm : IsAdmissibleControl S hS (oneInputOperator S hS b)) :
    (IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T) →
      InnerProductSpace.IsMinimalFamily ℂ
        (fun j : ℕ ↦
          expMomentVec (t₁ - T) (lam j)
            (ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b))) ∧
    (InnerProductSpace.IsStronglyMinimal ℂ
        (fun j : ℕ ↦
          expMomentVec (t₁ - T) (lam j)
            (ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b)) →
      (∀ x₀ : X, Summable (fun j : ℕ ↦ ‖⟪(ψ j : X), x₀⟫_ℂ‖ ^ 2)) →
      IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T)) :=
  ⟨theorem3_1_necessary S hS b hψ hbio hexp.nonneg ht1,
    theorem3_1_sufficient S hS b hψ hbio ht1 hexp hadm⟩

end Theorem31

/-! ### Strongly minimal eigenvector family (Theorem 3.2, `main.tex:507-560`) -/

section Theorem32

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- Minimality of `{τ ↦ exp (-lam j * τ) * extrapDualPairing (ψ j) b}_{j ∈ ℕ}` in
`L²([0, t₁ - T], ℂ)` is necessary for exact null-controllability on `[0, t₁]` (`0 ≤ T < t₁`) by
controls vanishing after `t₁ - T`. -/
theorem theorem3_2_necessary (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    {T t₁ : ℝ} (hT : 0 ≤ T) (ht1 : T < t₁)
    (hctrl : IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T)) :
    InnerProductSpace.IsMinimalFamily ℂ
      (fun j : ℕ ↦
        expMomentVec (t₁ - T) (lam j)
          (ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b)) :=
  theorem3_1_necessary S hS b hψ hbio hT ht1 hctrl

/-- When the eigenvector family `φ` is strongly minimal, `(lam j).re` is bounded below by some
`β ∈ ℝ`, and `{τ ↦ exp (-lam j * τ) * extrapDualPairing (ψ j) b}_{j ∈ ℕ}` is strongly minimal in
`L²([0, t₁ - T], ℂ)`, the single-input evolution equation is exact null-controllable on `[0, t₁]`
(`T < t₁`) by controls vanishing after `t₁ - T`. -/
theorem theorem3_2_sufficient (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    (hφ : InnerProductSpace.IsStronglyMinimal ℂ φ)
    {T t₁ : ℝ} (ht1 : T < t₁)
    (hexp : HasUniformEigenvectorExpansion S T lam φ)
    (hadm : IsAdmissibleControl S hS (oneInputOperator S hS b))
    (hre : ∃ β : ℝ, ∀ j : ℕ, β ≤ (lam j).re)
    (hstrong : InnerProductSpace.IsStronglyMinimal ℂ
      (fun j : ℕ ↦
        expMomentVec (t₁ - T) (lam j)
          (ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b))) :
    IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T) := by
  obtain ⟨β, hβ⟩ := hre
  obtain ⟨α, hα, hα_bound⟩ :=
    InnerProductSpace.isStronglyMinimal_iff_exists_pos_fin_bound.mp hφ
  refine theorem3_1_sufficient S hS b hψ hbio ht1 hexp hadm hstrong fun x₀ ↦ ?_
  let t : ℝ := T + 1
  have ht : T < t := lt_add_one T
  have ht_nn : 0 ≤ t := by linarith [hexp.nonneg]
  let sSeq : ℕ → X := fun N ↦
    ∑ j ∈ Finset.range N, (⟪(ψ j : X), x₀⟫_ℂ * Complex.exp (lam j * (t : ℂ))) • φ j
  have hlim : Tendsto sSeq atTop (𝓝 (S.realOperator t x₀)) :=
    hexp.tendsto_sum_inner hψ hbio x₀ ht
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let M : ℝ := max (‖S.realOperator t x₀‖ + 1) (∑ k ∈ Finset.range N₀, ‖sSeq k‖)
  have hsSeq_le : ∀ N : ℕ, ‖sSeq N‖ ≤ M := fun N ↦ by
    by_cases hN : N₀ ≤ N
    · have hdist : dist (sSeq N) (S.realOperator t x₀) < 1 := hN₀ N hN
      have htri : ‖sSeq N‖ ≤ ‖S.realOperator t x₀‖ + dist (sSeq N) (S.realOperator t x₀) := by
        rw [dist_eq_norm]
        simpa only [add_comm ‖S.realOperator t x₀‖] using
          norm_le_insert' (sSeq N) (S.realOperator t x₀)
      exact (htri.trans (by linarith)).trans (le_max_left _ _)
    · exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (lt_of_not_ge hN))).trans (le_max_right _ _)
  let w : ℝ := α * Real.exp (β * t) ^ 2
  have hw_pos : 0 < w := mul_pos hα (sq_pos_of_pos (Real.exp_pos _))
  refine summable_of_sum_range_le (c := M ^ 2 / w) (fun j ↦ sq_nonneg _) fun N ↦ ?_
  let cFin : Fin N → ℂ := fun i ↦ ⟪(ψ i : X), x₀⟫_ℂ * Complex.exp (lam i * (t : ℂ))
  have hfin_eq_sum : ∑ i : Fin N, cFin i • φ i = sSeq N := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [cFin, Finset.mem_range.mp hj]
  have hfin_norm_eq :
      ∑ i : Fin N, ‖cFin i‖ ^ 2 =
        ∑ j ∈ Finset.range N, ‖⟪(ψ j : X), x₀⟫_ℂ * Complex.exp (lam j * (t : ℂ))‖ ^ 2 := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [cFin, Finset.mem_range.mp hj]
  have hstep1 :
      α * ∑ j ∈ Finset.range N, ‖⟪(ψ j : X), x₀⟫_ℂ * Complex.exp (lam j * (t : ℂ))‖ ^ 2 ≤
        M ^ 2 := by
    have hbnd := hα_bound N cFin
    rw [hfin_norm_eq, hfin_eq_sum] at hbnd
    exact hbnd.trans (pow_le_pow_left₀ (norm_nonneg _) (hsSeq_le N) 2)
  have hterm_le : ∀ j : ℕ,
      ‖⟪(ψ j : X), x₀⟫_ℂ‖ ^ 2 * Real.exp (β * t) ^ 2 ≤
        ‖⟪(ψ j : X), x₀⟫_ℂ * Complex.exp (lam j * (t : ℂ))‖ ^ 2 := fun j ↦ by
    rw [norm_mul, mul_pow, Complex.norm_exp]
    have hre_eq : (lam j * (t : ℂ)).re = (lam j).re * t := by
      simp [Complex.mul_re]
    rw [hre_eq]
    have hexp_le : Real.exp (β * t) ≤ Real.exp ((lam j).re * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hβ j) ht_nn)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2) (sq_nonneg _)
  have hstep2 :
      w * ∑ j ∈ Finset.range N, ‖⟪(ψ j : X), x₀⟫_ℂ‖ ^ 2 ≤ M ^ 2 := by
    have hsum_le :
        (∑ j ∈ Finset.range N, ‖⟪(ψ j : X), x₀⟫_ℂ‖ ^ 2) * Real.exp (β * t) ^ 2 ≤
          ∑ j ∈ Finset.range N, ‖⟪(ψ j : X), x₀⟫_ℂ * Complex.exp (lam j * (t : ℂ))‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ hterm_le j
    have hmul :
        w * ∑ j ∈ Finset.range N, ‖⟪(ψ j : X), x₀⟫_ℂ‖ ^ 2 =
          α * ((∑ j ∈ Finset.range N, ‖⟪(ψ j : X), x₀⟫_ℂ‖ ^ 2) * Real.exp (β * t) ^ 2) := by
      dsimp [w]; ring
    rw [hmul]
    exact (mul_le_mul_of_nonneg_left hsum_le hα.le).trans hstep1
  exact (le_div_iff₀' hw_pos).mpr hstep2

/-- Necessary and sufficient conditions for exact null-controllability on `[0, t₁]` (`T < t₁`) by
controls vanishing after `t₁ - T` when the eigenvector family `φ` of `A` is strongly minimal:
minimality of `{τ ↦ exp (-lam j * τ) * extrapDualPairing (ψ j) b}_{j ∈ ℕ}` is necessary, and
strong minimality together with a uniform lower bound on `(lam j).re` is sufficient. -/
theorem theorem3_2 (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    (hφ : InnerProductSpace.IsStronglyMinimal ℂ φ)
    {T t₁ : ℝ} (ht1 : T < t₁)
    (hexp : HasUniformEigenvectorExpansion S T lam φ)
    (hadm : IsAdmissibleControl S hS (oneInputOperator S hS b)) :
    (IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T) →
      InnerProductSpace.IsMinimalFamily ℂ
        (fun j : ℕ ↦
          expMomentVec (t₁ - T) (lam j)
            (ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b))) ∧
    ((∃ β : ℝ, ∀ j : ℕ, β ≤ (lam j).re) →
      InnerProductSpace.IsStronglyMinimal ℂ
        (fun j : ℕ ↦
          expMomentVec (t₁ - T) (lam j)
            (ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b)) →
      IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T)) :=
  ⟨theorem3_2_necessary S hS b hψ hbio hexp.nonneg ht1,
    theorem3_2_sufficient S hS b hψ hbio hφ ht1 hexp hadm⟩

end Theorem32

/-! ### Riesz-basis eigenvectors and input-weight stability (Theorem 3.3, Lemma 3.1) -/

section Theorem33AndLemma31

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- When `φ` forms a Riesz basis of `X` biorthogonal to adjoint eigenvectors `ψ` of `S`, the
uniform eigenvector expansion property `HasUniformEigenvectorExpansion S 0 lam φ` holds on every
compact subinterval `[T₁, T₂] ⊂ (0, ∞)`. -/
theorem hasUniformEigenvectorExpansion_zero_of_isRieszBasis
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    {A B : ℝ} (hφ_rb : InnerProductSpace.IsRieszBasis ℂ φ A B) :
    HasUniformEigenvectorExpansion S 0 lam φ := by
  have hf := hφ_rb.isHilbertFrame
  have hrs := (InnerProductSpace.isRieszBasis_iff.mp hφ_rb).1
  have hdual_bessel := hf.isHilbertFrame_dualFamily.isBesselFamily
  have hψ_eq : (fun j : ℕ ↦ (ψ j : X)) = hf.dualFamily :=
    hφ_rb.eq_dualFamily_of_biorthogonal hbio
  have hA_pos : 0 < A := (InnerProductSpace.isHilbertFrame_iff.mp hf).1
  have hAB : A ≤ B := (InnerProductSpace.isHilbertFrame_iff.mp hf).2.1
  have hB_nn : 0 ≤ B := hA_pos.le.trans hAB
  let P : ℕ → X → X := fun N x ↦ ∑ j ∈ Finset.range N, ⟪hf.dualFamily j, x⟫_ℂ • φ j
  have hP_sub : ∀ (N : ℕ) (x y : X),
      ‖P N x - P N y‖ ≤ √(B * A⁻¹) * ‖x - y‖ := fun N x y ↦ by
    have hdiff : P N x - P N y = ∑ j ∈ Finset.range N, ⟪hf.dualFamily j, x - y⟫_ℂ • φ j := by
      dsimp [P]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sub_right, sub_smul]
    have hsq1 :
        ‖P N x - P N y‖ ^ 2 ≤
          B * ∑ j ∈ Finset.range N, ‖⟪hf.dualFamily j, x - y⟫_ℂ‖ ^ 2 := by
      rw [hdiff]
      exact hrs.norm_sum_sq_le (Finset.range N) (fun j ↦ ⟪hf.dualFamily j, x - y⟫_ℂ)
    have hsq2 :
        ∑ j ∈ Finset.range N, ‖⟪hf.dualFamily j, x - y⟫_ℂ‖ ^ 2 ≤ A⁻¹ * ‖x - y‖ ^ 2 :=
      ((hdual_bessel.summable (x - y)).sum_le_tsum (Finset.range N)
        fun j _ ↦ sq_nonneg _).trans (hdual_bessel.tsum_le (x - y))
    have hsq : ‖P N x - P N y‖ ^ 2 ≤ (√(B * A⁻¹) * ‖x - y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hB_nn (inv_nonneg.mpr hA_pos.le)), mul_assoc]
      exact hsq1.trans (mul_le_mul_of_nonneg_left hsq2 hB_nn)
    exact nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by simpa only [sq] using hsq)
  have hP_pt : ∀ x : X, Tendsto (fun N : ℕ ↦ P N x) atTop (𝓝 x) := fun x ↦
    (hf.hasSum_dualFamily_inner x).tendsto_sum_nat
  refine hasUniformEigenvectorExpansion_iff.mpr
    ⟨le_rfl, fun z₀ ↦ ⟨fun j ↦ ⟪(ψ j : X), z₀⟫_ℂ, fun T₁ T₂ hT₁ hT₁₂ ↦ ?_⟩⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let L : ℝ := √(B * A⁻¹) + 1
  have hL_pos : 0 < L := by positivity
  let r : ℝ := ε / (3 * L)
  have hr_pos : 0 < r := div_pos hε (by positivity)
  let K : Set X := (fun t : ℝ ↦ S.realOperator t z₀) '' Set.Icc T₁ T₂
  have hK : IsCompact K := isCompact_Icc.image (S.continuous_realOperator_apply z₀)
  obtain ⟨F, hF_sub, hF_cov⟩ :=
    hK.elim_nhds_subcover (fun x ↦ Metric.ball x r) fun x _ ↦ Metric.ball_mem_nhds x hr_pos
  have hev : ∀ᶠ N : ℕ in atTop, ∀ y ∈ F, dist (P N y) y < ε / 3 :=
    (Filter.eventually_all_finset F).mpr fun y _ ↦
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp (hP_pt y)) (ε / 3) (by positivity))
  refine hev.mono fun N hN t ht ↦ ?_
  have ht_nn : 0 ≤ t := hT₁.le.trans ht.1
  have hsum_eq :
      (∑ j ∈ Finset.range N, (⟪(ψ j : X), z₀⟫_ℂ * Complex.exp (lam j * (t : ℂ))) • φ j) =
        P N (S.realOperator t z₀) := by
    dsimp [P]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq : hf.dualFamily j = (ψ j : X) := (congr_fun hψ_eq j).symm
    have hsem := S.inner_apply_eq_exp_mul_of_adjoint_eigenvector hS (hψ j) t.toNNReal z₀
    rw [← S.realOperator_def, Real.coe_toNNReal t ht_nn] at hsem
    rw [hj_eq, hsem, mul_comm]
  rw [hsum_eq]
  have hx_mem : S.realOperator t z₀ ∈ K := ⟨t, ht, rfl⟩
  obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF_cov hx_mem)
  have hxy_norm : ‖S.realOperator t z₀ - y‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hxy
  have htri :
      dist (S.realOperator t z₀) (P N (S.realOperator t z₀)) ≤
        ‖S.realOperator t z₀ - y‖ + dist (P N y) y + ‖P N y - P N (S.realOperator t z₀)‖ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsplit :
        S.realOperator t z₀ - P N (S.realOperator t z₀) =
          (S.realOperator t z₀ - y) + (y - P N y) + (P N y - P N (S.realOperator t z₀)) := by
      abel
    rw [hsplit, norm_sub_rev (P N y) y]
    linarith [norm_add_le ((S.realOperator t z₀ - y) + (y - P N y))
      (P N y - P N (S.realOperator t z₀)),
      norm_add_le (S.realOperator t z₀ - y) (y - P N y)]
  have hP_lip : ‖P N y - P N (S.realOperator t z₀)‖ ≤ √(B * A⁻¹) * ‖S.realOperator t z₀ - y‖ := by
    rw [norm_sub_rev (S.realOperator t z₀) y]
    exact hP_sub N y (S.realOperator t z₀)
  have hcalc :
      ‖S.realOperator t z₀ - y‖ + dist (P N y) y + ‖P N y - P N (S.realOperator t z₀)‖ < ε := by
    have h1 : ‖S.realOperator t z₀ - y‖ + ‖P N y - P N (S.realOperator t z₀)‖ ≤
        L * ‖S.realOperator t z₀ - y‖ := by
      dsimp [L]
      linarith [hP_lip]
    have h2 : L * ‖S.realOperator t z₀ - y‖ < ε / 3 := by
      have hLr : L * r = ε / 3 := by
        dsimp [r]
        field_simp [hL_pos.ne']
      linarith [mul_lt_mul_of_pos_left hxy_norm hL_pos]
    linarith [hN y hyF]
  exact htri.trans_lt hcalc

/-- When the eigenvector family `φ` of `A` forms a Riesz basis of `X`, exact null-controllability
of `x'(t) = A x(t) + b u(t)` on `[0, t₁]` (`T < t₁`) by controls vanishing after `t₁ - T` holds
if and only if `{τ ↦ exp (-lam j * τ) * extrapDualPairing (ψ j) b}_{j ∈ ℕ}` is strongly minimal
in `L²([0, t₁ - T], ℂ)`. -/
theorem theorem3_3 (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    {A B : ℝ} (hφ_rb : InnerProductSpace.IsRieszBasis ℂ φ A B)
    {T t₁ : ℝ} (ht1 : T < t₁)
    (hexp : HasUniformEigenvectorExpansion S T lam φ)
    (hadm : IsAdmissibleControl S hS (oneInputOperator S hS b)) :
    IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T) ↔
      InnerProductSpace.IsStronglyMinimal ℂ
        (fun j : ℕ ↦
          expMomentVec (t₁ - T) (lam j)
            (ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b)) := by
  have hψ_eq : (fun j : ℕ ↦ (ψ j : X)) = hφ_rb.isHilbertFrame.dualFamily :=
    hφ_rb.eq_dualFamily_of_biorthogonal hbio
  constructor
  · intro hctrl
    refine (isStronglyMinimal_expMomentVec_iff_neg_integral_moment (t₁ - T) lam
      (fun j ↦ ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b)).mpr fun c hc ↦ ?_
    let cLp : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨c, memℓp_gen (by simpa [Real.rpow_two] using hc)⟩
    let x₀ : X := hφ_rb.isHilbertFrame.isBesselFamily.synthesisCLM cLp
    have hcoeff : ∀ j : ℕ, ⟪(ψ j : X), x₀⟫_ℂ = c j := fun j ↦ by
      have hj_eq : (ψ j : X) = hφ_rb.isHilbertFrame.dualFamily j := congr_fun hψ_eq j
      rw [hj_eq,
        ← hφ_rb.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM_apply]
      have hcomp :=
        DFunLike.congr_fun hφ_rb.dualFamily_analysisCLM_comp_synthesisCLM cLp
      exact congr_fun (congr_arg Subtype.val hcomp) j
    obtain ⟨uLp, huLp⟩ := theorem2_1_necessary S hS b hψ hexp.nonneg ht1 hctrl x₀
    exact ⟨uLp, fun j ↦ (hcoeff j).symm.trans (huLp j)⟩
  · intro hstrong
    have hsq : ∀ x₀ : X, Summable (fun j : ℕ ↦ ‖⟪(ψ j : X), x₀⟫_ℂ‖ ^ 2) := fun x₀ ↦ by
      have hsum :=
        hφ_rb.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.summable x₀
      have hfn :
          (fun j : ℕ ↦ ‖⟪(ψ j : X), x₀⟫_ℂ‖ ^ 2) =
            fun j : ℕ ↦ ‖⟪hφ_rb.isHilbertFrame.dualFamily j, x₀⟫_ℂ‖ ^ 2 := by
        ext j
        rw [congr_fun hψ_eq j]
      rwa [hfn]
    exact theorem3_1_sufficient S hS b hψ hbio ht1 hexp hadm hstrong hsq

/-- Specialization of the Riesz-basis exact null-controllability equivalence to `T = 0`: when `φ`
forms a Riesz basis of `X` biorthogonal to `ψ`, exact null-controllability on `[0, t₁]` (`t₁ > 0`)
is equivalent to strong minimality of
`{τ ↦ exp (-lam j * τ) * extrapDualPairing (ψ j) b}_{j ∈ ℕ}` in `L²([0, t₁], ℂ)`. -/
theorem theorem3_3_zero (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    {A B : ℝ} (hφ_rb : InnerProductSpace.IsRieszBasis ℂ φ A B)
    {t₁ : ℝ} (ht1 : 0 < t₁)
    (hadm : IsAdmissibleControl S hS (oneInputOperator S hS b)) :
    IsExactNullControllable S hS (oneInputOperator S hS b) t₁ t₁ ↔
      InnerProductSpace.IsStronglyMinimal ℂ
        (fun j : ℕ ↦
          expMomentVec t₁ (lam j)
            (ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b)) := by
  have hexp : HasUniformEigenvectorExpansion S 0 lam φ :=
    hasUniformEigenvectorExpansion_zero_of_isRieszBasis S hS hψ hbio hφ_rb
  have h := theorem3_3 S hS b hψ hbio hφ_rb ht1 hexp hadm
  rwa [sub_zero] at h

/-- If the unweighted exponential family `{τ ↦ exp (-lam j * τ)}_{j ∈ ℕ}` is strongly minimal in
`L²([0, a], ℂ)` and the scalar weights satisfy `‖b j‖ ≥ β > 0` uniformly in `j ∈ ℕ`, then the
weighted family `{τ ↦ exp (-lam j * τ) * b j}_{j ∈ ℕ}` is also strongly minimal in
`L²([0, a], ℂ)`. -/
theorem lemma3_1 {a : ℝ} {lam b : ℕ → ℂ}
    (hstrong : InnerProductSpace.IsStronglyMinimal ℂ (fun j : ℕ ↦ expMomentVec a (lam j) 1))
    (hb : ∃ β : ℝ, 0 < β ∧ ∀ j : ℕ, β ≤ ‖b j‖) :
    InnerProductSpace.IsStronglyMinimal ℂ (fun j : ℕ ↦ expMomentVec a (lam j) (b j)) := by
  obtain ⟨α, hα, hα_bound⟩ :=
    InnerProductSpace.isStronglyMinimal_iff_exists_pos_fin_bound.mp hstrong
  obtain ⟨β, hβ_pos, hβ⟩ := hb
  refine InnerProductSpace.isStronglyMinimal_iff_exists_pos_fin_bound.mpr
    ⟨α * β ^ 2, mul_pos hα (sq_pos_of_pos hβ_pos), fun n c ↦ ?_⟩
  have hvec_eq :
      (∑ i : Fin n, c i • expMomentVec a (lam i) (b i)) =
        ∑ i : Fin n, (c i * b i) • expMomentVec a (lam i) 1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_expMomentVec_one a (lam i) (b i), smul_smul]
  have hsum_le :
      (∑ i : Fin n, ‖c i‖ ^ 2) * β ^ 2 ≤ ∑ i : Fin n, ‖c i * b i‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ_pos.le (hβ i) 2) (sq_nonneg _)
  have hmul :
      (α * β ^ 2) * ∑ i : Fin n, ‖c i‖ ^ 2 =
        α * ((∑ i : Fin n, ‖c i‖ ^ 2) * β ^ 2) := by
    ring
  rw [hvec_eq, hmul]
  exact (mul_le_mul_of_nonneg_left hsum_le hα.le).trans (hα_bound n fun i ↦ c i * b i)

end Theorem33AndLemma31

end

end Papers.arxiv_0906_3303
