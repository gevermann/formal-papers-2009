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

public import Papers.arxiv_0906_3303.Defs

/-!
# Moment Problem Reduction and Strong Minimality

Reduction of single-input exact null-controllability to an infinite exponential moment problem in
$L^2([0, t_1 - T], \mathbb{C})$ and characterization of square-summable Hilbert-space moment
solvability via strong minimality, formalizing Section 2 of B. Shklyar, *"On Zero Controllability
of Evolution Equations"* (`arXiv:0906.3303v1`).

## Main declarations

- **Exponential moment equivalence**:
  `Papers.arxiv_0906_3303.theorem2_1_necessary`,
  `Papers.arxiv_0906_3303.theorem2_1_sufficient`,
  `Papers.arxiv_0906_3303.theorem2_1`.
- **Minimality, Boas's theorem, and strong minimality**:
  `Papers.arxiv_0906_3303.isMinimalFamily_def_shklyar`,
  `Papers.arxiv_0906_3303.boas_moment_theorem`,
  `Papers.arxiv_0906_3303.isStronglyMinimal_def_shklyar`,
  `Papers.arxiv_0906_3303.theorem2_2`,
  `Papers.arxiv_0906_3303.isStronglyMinimal_expMomentVec_iff_neg_integral_moment`.

## Source correspondence

From `main.tex` (`arXiv:0906.3303v1`, Section 2, `main.tex:239-434`;
note resetting the definition counter at `main.tex:199` makes the two definitions in Section 2
compile as Definition 2.1 and Definition 2.2):

- Theorem 2.1 (eq. `(2.4)`, `main.tex:239-310`): `theorem2_1_necessary`,
  `theorem2_1_sufficient`, `theorem2_1`.
- Definition 2.1 (`main.tex:342-350`): `isMinimalFamily_def_shklyar`.
- Boas's Theorem (`main.tex:358-370`, eq. `(2.11)`): `boas_moment_theorem`.
- Definition 2.2 (`main.tex:400-404`): `isStronglyMinimal_def_shklyar`.
- Theorem 2.2 (eq. `(2.14)`, `main.tex:426-434`): `theorem2_2`,
  `isStronglyMinimal_expMomentVec_iff_neg_integral_moment`.

## Formalization notes

Equation `(2.14)` (`main.tex:432`) writes $\sum_{j=1}^\infty c_j^2 < \infty$ for complex sequences
$\{c_j\}$; formalized with $\sum_{j=0}^\infty \lVert c_j \rVert^2 < \infty$. See
`Papers/arxiv_0906_3303/README.md` (`## Formalization Notes`).
-/

open scoped BigOperators ENNReal InnerProductSpace Topology
open MeasureTheory Filter OperatorSemigroup TauCeti.Semigroups

namespace Papers.arxiv_0906_3303

@[expose] public section

/-! ### Equivalence of exact null-controllability and the exponential moment problem -/

section Theorem21

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- **Necessity of the exponential moment problem:** if the single-input equation
`x'(t) = A x(t) + b u(t)` is exact null-controllable on `[0, t₁]` (`0 ≤ T < t₁`) by controls
vanishing after `t₁ - T`, then for every initial state `x₀ ∈ X` there exists
`uLp ∈ L²([0, t₁ - T], ℂ)` solving
`⟪(ψ j : X), x₀⟫_ℂ = - ∫ τ in [0, t₁ - T], exp (-lam j * τ) * extrapDualPairing (ψ j) b * uLp τ`.
-/
theorem theorem2_1_necessary {ι : Type*} (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ι → ℂ} {ψ : ι → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ι, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    {T t₁ : ℝ} (hT : 0 ≤ T) (ht1 : T < t₁)
    (hctrl : IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T))
    (x₀ : X) :
    ∃ uLp : Lp ℂ 2 (volume.restrict (Set.Icc 0 (t₁ - T))),
      ∀ j : ι,
        ⟪(ψ j : X), x₀⟫_ℂ =
          - ∫ τ in Set.Icc 0 (t₁ - T),
            Complex.exp (-lam j * (τ : ℂ)) *
              ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b * uLp τ := by
  obtain ⟨u, hu_mem, hu_zero, hzero⟩ := isExactNullControllable_iff.mp hctrl x₀
  have ht1_nn : 0 ≤ t₁ := hT.trans ht1.le
  have ha_nn : 0 ≤ t₁ - T := sub_nonneg.mpr ht1.le
  have ha_le : t₁ - T ≤ t₁ := sub_le_self t₁ hT
  have hu_ioc_t1 : MemLp u 2 (volume.restrict (Set.Ioc 0 t₁)) :=
    memLp_Ioc_of_memLp_Icc_of_ae_zero_Ici hu_mem hu_zero
  let uLp := hu_mem.toLp u
  refine ⟨uLp, fun j ↦ ?_⟩
  have hpair := extrapDualPairing_extrapMildSolution_eq S hS b (hψ j) x₀ ht1_nn hu_ioc_t1
  rw [hzero, map_zero] at hpair
  have hsum_zero :
      ⟪(ψ j : X), x₀⟫_ℂ +
        ∫ τ in Set.Ioc 0 t₁,
          Complex.exp (-lam j * (τ : ℂ)) *
            ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b * u τ = 0 :=
    (mul_eq_zero.mp hpair.symm).resolve_left (Complex.exp_ne_zero _)
  let g : ℝ → ℂ := fun τ ↦
    Complex.exp (-lam j * (τ : ℂ)) * ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b
  have hg_cont : Continuous g := by fun_prop
  have hint_fn_int : IntegrableOn (fun τ : ℝ ↦ g τ * u τ) (Set.Ioc 0 t₁) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t₁)) := ⟨by simp⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    have hbnd : ∀ᵐ τ ∂(volume.restrict (Set.Ioc 0 t₁)), ‖g τ‖ ≤ C :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun τ hτ ↦ hC τ ⟨hτ.1.le, hτ.2⟩)
    exact (hu_ioc_t1.integrable one_le_two).bdd_mul hg_cont.aestronglyMeasurable hbnd
  have hsplit :
      (∫ τ in Set.Ioc 0 t₁, g τ * u τ) =
        (∫ τ in Set.Ioc 0 (t₁ - T), g τ * u τ) + (∫ τ in Set.Ioc (t₁ - T) t₁, g τ * u τ) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc ha_nn ha_le]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1)
      measurableSet_Ioc
      (hint_fn_int.mono_set (Set.Ioc_subset_Ioc_right ha_le))
      (hint_fn_int.mono_set (Set.Ioc_subset_Ioc_left ha_nn))
  have htail : (∫ τ in Set.Ioc (t₁ - T) t₁, g τ * u τ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hae_ici : ∀ᵐ τ ∂(volume : Measure ℝ), t₁ - T ≤ τ → u τ = 0 :=
      (ae_restrict_iff' measurableSet_Ici).mp hu_zero
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hae_ici] with τ hτ hτ_mem
    rw [hτ hτ_mem.1.le, mul_zero]
    rfl
  have hhead : (∫ τ in Set.Ioc 0 (t₁ - T), g τ * u τ) = ∫ τ in Set.Icc 0 (t₁ - T), g τ * uLp τ := by
    rw [restrict_Ioc_eq_restrict_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hu_mem.coeFn_toLp] with τ hτ
    dsimp [uLp]
    rw [hτ]
  have htot : ⟪(ψ j : X), x₀⟫_ℂ + ∫ τ in Set.Icc 0 (t₁ - T), g τ * uLp τ = 0 := by
    have hsum' : ⟪(ψ j : X), x₀⟫_ℂ + ∫ τ in Set.Ioc 0 t₁, g τ * u τ = 0 := hsum_zero
    rw [hsplit, htail, add_zero, hhead] at hsum'
    exact hsum'
  exact eq_neg_of_add_eq_zero_left htot

/-- **Sufficiency of the exponential moment problem:** if `B = (· • b)` is admissible, `(φ, ψ)` is
a biorthogonal eigenvector system satisfying `HasUniformEigenvectorExpansion S T lam φ`, and for
every `x₀ ∈ X` the infinite exponential moment problem admits a solution `uLp ∈ L²([0, t₁ - T], ℂ)`,
then the single-input equation is exact null-controllable on `[0, t₁]` (`T < t₁`) by controls
vanishing after `t₁ - T`. -/
theorem theorem2_1_sufficient (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    {T t₁ : ℝ} (ht1 : T < t₁)
    (hexp : HasUniformEigenvectorExpansion S T lam φ)
    (hadm : IsAdmissibleControl S hS (oneInputOperator S hS b))
    (hmom : ∀ x₀ : X, ∃ uLp : Lp ℂ 2 (volume.restrict (Set.Icc 0 (t₁ - T))),
      ∀ j : ℕ,
        ⟪(ψ j : X), x₀⟫_ℂ =
          - ∫ τ in Set.Icc 0 (t₁ - T),
            Complex.exp (-lam j * (τ : ℂ)) *
              ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b * uLp τ) :
    IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T) := by
  refine isExactNullControllable_iff.mpr fun x₀ ↦ ?_
  obtain ⟨uLp, huLp⟩ := hmom x₀
  have hT : 0 ≤ T := hexp.nonneg
  have ha_nn : 0 ≤ t₁ - T := sub_nonneg.mpr ht1.le
  have ha_le : t₁ - T ≤ t₁ := sub_le_self t₁ hT
  let u : ℝ → ℂ := (Set.Icc 0 (t₁ - T)).indicator (uLp : ℝ → ℂ)
  have hu_ae_icc : u =ᵐ[volume.restrict (Set.Icc 0 (t₁ - T))] (uLp : ℝ → ℂ) :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun τ hτ ↦ Set.indicator_of_mem hτ (uLp : ℝ → ℂ))
  have hu_mem : MemLp u 2 (volume.restrict (Set.Icc 0 (t₁ - T))) :=
    (Lp.memLp uLp).ae_eq hu_ae_icc.symm
  have hu_zero : ∀ᵐ t ∂(volume.restrict (Set.Ici (t₁ - T))), u t = 0 := by
    refine (ae_restrict_iff' measurableSet_Ici).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (t₁ - T))] with t ht_ne ht_ici
    have ht_notMem : t ∉ Set.Icc 0 (t₁ - T) := fun hmem ↦
      ht_ne (le_antisymm hmem.2 ht_ici)
    exact Set.indicator_of_notMem ht_notMem (uLp : ℝ → ℂ)
  have hu_all : ∀ T' : ℝ, 0 ≤ T' → MemLp u 2 (volume.restrict (Set.Ioc 0 T')) := fun T' _ ↦
    memLp_Ioc_of_memLp_Icc_of_ae_zero_Ici hu_mem hu_zero
  obtain ⟨z₀, hz₀⟩ := hadm.extrapMildSolution_mem_range x₀ hu_all ha_nn
  have hz₀_inner : ∀ j : ℕ, ⟪(ψ j : X), z₀⟫_ℂ = 0 := fun j ↦ by
    have hpair :=
      extrapDualPairing_extrapMildSolution_eq S hS b (hψ j) x₀ ha_nn (hu_all (t₁ - T) ha_nn)
    rw [← hz₀, ComplexExtrapolationSpace.extrapDualPairing_embedCLM] at hpair
    have hint_eq :
        (∫ τ in Set.Ioc 0 (t₁ - T),
          Complex.exp (-lam j * (τ : ℂ)) *
            ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b * u τ) =
          ∫ τ in Set.Icc 0 (t₁ - T),
            Complex.exp (-lam j * (τ : ℂ)) *
              ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b * uLp τ := by
      rw [restrict_Ioc_eq_restrict_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae_icc] with τ hτ
      rw [hτ]
    rw [hpair, hint_eq, huLp j, neg_add_cancel, mul_zero]
  have hsem_T : S.realOperator T z₀ = 0 :=
    hexp.apply_eq_zero_of_forall_inner_eq_zero hψ hbio hz₀_inner le_rfl
  let S_ext := ComplexExtrapolationSpace.extSemigroup S hS
  have hsol_t1 : extrapMildSolution S hS (oneInputOperator S hS b) x₀ u t₁ = 0 := by
    have ht1_eq : t₁ = (t₁ - T) + T := by ring
    rw [ht1_eq, extrapMildSolution_add_right S hS (oneInputOperator S hS b) x₀ ha_nn hT
      (hu_all ((t₁ - T) + T) (add_nonneg ha_nn hT))]
    have hfirst :
        S_ext.realOperator T
            (extrapMildSolution S hS (oneInputOperator S hS b) x₀ u (t₁ - T)) = 0 := by
      change (ComplexExtrapolationSpace.extSemigroup S hS).realOperator T
          (extrapMildSolution S hS (oneInputOperator S hS b) x₀ u (t₁ - T)) = 0
      rw [← hz₀, (ComplexExtrapolationSpace.extSemigroup S hS).realOperator_def,
        ComplexExtrapolationSpace.extSemigroup_apply_embedCLM, ← S.realOperator_def, hsem_T,
        map_zero]
    have hsecond :
        (∫ s in Set.Ioc 0 T,
          (ComplexExtrapolationSpace.extSemigroup S hS).realOperator (T - s)
            (oneInputOperator S hS b (u ((t₁ - T) + s)))) = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hae_ici : ∀ᵐ τ ∂(volume : Measure ℝ), t₁ - T ≤ τ → u τ = 0 :=
        (ae_restrict_iff' measurableSet_Ici).mp hu_zero
      have hae_shift : ∀ᵐ s ∂(volume : Measure ℝ), t₁ - T ≤ (t₁ - T) + s → u ((t₁ - T) + s) = 0 :=
        (measurePreserving_add_left volume (t₁ - T)).quasiMeasurePreserving.ae hae_ici
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      filter_upwards [hae_shift] with s hs hs_ioc
      rw [hs (le_add_of_nonneg_right hs_ioc.1.le), map_zero, map_zero]
      rfl
    rw [hfirst, hsecond, add_zero]
  exact ⟨u, hu_mem, hu_zero, hsol_t1⟩

/-- Under admissibility of `B = (· • b)` and the uniform biorthogonal eigenvector expansion
assumption on `[T₁, T₂]` (`T < T₁ < T₂`), the single-input evolution equation is exact
null-controllable on `[0, t₁]` (`T < t₁`) by controls vanishing after `t₁ - T` if and only if the
infinite exponential moment problem is solvable in `L²([0, t₁ - T], ℂ)` for every initial state
`x₀ ∈ X`. -/
theorem theorem2_1 (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (b : ComplexExtrapolationSpace S hS)
    {lam : ℕ → ℂ} {φ : ℕ → X} {ψ : ℕ → (S.complexAdjointGenerator hS).domain}
    (hψ : ∀ j : ℕ, S.complexAdjointGenerator hS (ψ j) = star (lam j) • (ψ j : X))
    (hbio : ∀ j k : ℕ, ⟪(ψ j : X), φ k⟫_ℂ = if j = k then 1 else 0)
    {T t₁ : ℝ} (ht1 : T < t₁)
    (hexp : HasUniformEigenvectorExpansion S T lam φ)
    (hadm : IsAdmissibleControl S hS (oneInputOperator S hS b)) :
    IsExactNullControllable S hS (oneInputOperator S hS b) t₁ (t₁ - T) ↔
      ∀ x₀ : X, ∃ uLp : Lp ℂ 2 (volume.restrict (Set.Icc 0 (t₁ - T))),
        ∀ j : ℕ,
          ⟪(ψ j : X), x₀⟫_ℂ =
            - ∫ τ in Set.Icc 0 (t₁ - T),
              Complex.exp (-lam j * (τ : ℂ)) *
                ComplexExtrapolationSpace.extrapDualPairing S hS (ψ j) b * uLp τ :=
  ⟨theorem2_1_necessary S hS b hψ hexp.nonneg ht1,
    theorem2_1_sufficient S hS b hψ hbio ht1 hexp hadm⟩

end Theorem21

/-! ### Minimal sequences, Boas's theorem, and strong minimality -/

section MinimalAndBoas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A family `x : ι → H` is minimal if and only if no `x j` belongs to the closed linear span of
`{x k : k ≠ j}`. -/
theorem isMinimalFamily_def_shklyar {ι : Type*} (x : ι → H) :
    InnerProductSpace.IsMinimalFamily ℂ x ↔
      ∀ j : ι, x j ∉ (Submodule.span ℂ (x '' {k : ι | k ≠ j})).topologicalClosure :=
  InnerProductSpace.isMinimalFamily_iff

/-- **Riesz–Fischer moment characterization:** in a complex Hilbert space `H`, the moment problem
`c_j = ⟪x_j, g⟫_ℂ` (`j ∈ ℕ`) has a solution `g ∈ H` for every square-summable sequence
`c : ℕ → ℂ` if and only if there exists `γ > 0` such that
`γ * ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 ≤ ‖∑ j ∈ Finset.range n, c j • x j‖ ^ 2` for all `n : ℕ`
and all `c : ℕ → ℂ`. -/
theorem boas_moment_theorem [CompleteSpace H] (x : ℕ → H) :
    (∀ c : ℕ → ℂ, Summable (fun j : ℕ ↦ ‖c j‖ ^ 2) → ∃ g : H, ∀ j : ℕ, ⟪x j, g⟫_ℂ = c j) ↔
      ∃ γ : ℝ, 0 < γ ∧
        ∀ (n : ℕ) (c : ℕ → ℂ),
          γ * ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 ≤ ‖∑ j ∈ Finset.range n, c j • x j‖ ^ 2 := by
  rw [← InnerProductSpace.boas_rieszFischer_iff_summable_moment,
    ← InnerProductSpace.isStronglyMinimal_iff_isRieszFischer,
    InnerProductSpace.isStronglyMinimal_iff_exists_pos_fin_bound]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ ⟨fun h n c ↦ ?_, fun h n c ↦ ?_⟩
  · have hn := h n (fun i : Fin n ↦ c i)
    rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range] at hn
    have hs1 : ∑ k ∈ Finset.range n, (if h : k < n then ‖c k‖ ^ 2 else 0) =
        ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    have hs2 : ∑ j ∈ Finset.range n, (if h : j < n then c j • x j else 0) =
        ∑ j ∈ Finset.range n, c j • x j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
    rwa [hs1, hs2] at hn
  · let c' : ℕ → ℂ := fun i ↦ if hi : i < n then c ⟨i, hi⟩ else 0
    have hsum1 : ∑ k ∈ Finset.range n, ‖c' k‖ ^ 2 = ∑ k : Fin n, ‖c k‖ ^ 2 := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [c', Finset.mem_range.mp hk]
    have hsum2 : ∑ j ∈ Finset.range n, c' j • x j = ∑ j : Fin n, c j • x j := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [c', Finset.mem_range.mp hj]
    simpa only [hsum1, hsum2] using h n c'

/-- A sequence `x : ℕ → H` is strongly minimal if and only if
`γ^{min} = lim_{n → ∞} γ_n^{min} > 0`, where `γ_n^{min}` is the minimal eigenvalue of the
leading finite Gram matrix. -/
theorem isStronglyMinimal_def_shklyar (x : ℕ → H) :
    InnerProductSpace.IsStronglyMinimal ℂ x ↔
      ∃ γ : ℝ, 0 < γ ∧ Tendsto (InnerProductSpace.gramMinEigenvalue ℂ x) atTop (𝓝 γ) := by
  refine ⟨fun h ↦ ⟨⨅ n, InnerProductSpace.gramMinEigenvalue ℂ x n,
      InnerProductSpace.isStronglyMinimal_iff.mp h,
      InnerProductSpace.tendsto_gramMinEigenvalue_atTop ℂ x⟩, ?_⟩
  rintro ⟨γ, hγ, hlim⟩
  have huniq : (⨅ n, InnerProductSpace.gramMinEigenvalue ℂ x n) = γ :=
    tendsto_nhds_unique (InnerProductSpace.tendsto_gramMinEigenvalue_atTop ℂ x) hlim
  rw [InnerProductSpace.isStronglyMinimal_iff, huniq]
  exact hγ

/-- In a complex Hilbert space `H`, the linear moment problem `c_j = ⟪x_j, g⟫_ℂ` (`j ∈ ℕ`) has a
solution `g ∈ H` for every square-summable sequence `c : ℕ → ℂ` if and only if `x` is strongly
minimal. -/
theorem theorem2_2 [CompleteSpace H] (x : ℕ → H) :
    (∀ c : ℕ → ℂ, Summable (fun j : ℕ ↦ ‖c j‖ ^ 2) → ∃ g : H, ∀ j : ℕ, ⟪x j, g⟫_ℂ = c j) ↔
      InnerProductSpace.IsStronglyMinimal ℂ x :=
  (InnerProductSpace.boas_isStronglyMinimal_iff_summable_moment).symm

/-- For any `a : ℝ` and sequences `lam, b : ℕ → ℂ`, the exponential sequence
`{τ ↦ exp (-lam j * τ) * b j}_{j ∈ ℕ}` is strongly minimal in `L²([0, a], ℂ)` if and only if the
negative-sign moment problem `c j = - ∫ τ in [0, a], exp (-lam j * τ) * b j * uLp τ` is solvable in
`L²([0, a], ℂ)` for every square-summable `c : ℕ → ℂ`. -/
theorem isStronglyMinimal_expMomentVec_iff_neg_integral_moment
    (a : ℝ) (lam b : ℕ → ℂ) :
    InnerProductSpace.IsStronglyMinimal ℂ (fun j : ℕ ↦ expMomentVec a (lam j) (b j)) ↔
      ∀ c : ℕ → ℂ, Summable (fun j : ℕ ↦ ‖c j‖ ^ 2) →
        ∃ uLp : Lp ℂ 2 (volume.restrict (Set.Icc 0 a)),
          ∀ j : ℕ,
            c j = - ∫ τ in Set.Icc 0 a, Complex.exp (-lam j * (τ : ℂ)) * b j * uLp τ := by
  rw [← isStronglyMinimal_conjLp_iff, ← theorem2_2]
  refine forall₂_congr fun c _ ↦
    ⟨fun ⟨g, hg⟩ ↦ ⟨-g, fun j ↦ ?_⟩, fun ⟨uLp, huLp⟩ ↦ ⟨-uLp, fun j ↦ ?_⟩⟩
  · have hj := hg j
    rw [inner_conjLp_expMomentVec_eq_integral] at hj
    have hneg :
        (∫ τ in Set.Icc 0 a, Complex.exp (-lam j * (τ : ℂ)) * b j * (-g : Lp ℂ 2 _) τ) =
          - ∫ τ in Set.Icc 0 a, Complex.exp (-lam j * (τ : ℂ)) * b j * g τ := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg g] with τ hτ
      rw [hτ, Pi.neg_apply, mul_neg]
    rw [hneg, hj, neg_neg]
  · rw [inner_conjLp_expMomentVec_eq_integral]
    have hneg :
        (∫ τ in Set.Icc 0 a, Complex.exp (-lam j * (τ : ℂ)) * b j * (-uLp : Lp ℂ 2 _) τ) =
          - ∫ τ in Set.Icc 0 a, Complex.exp (-lam j * (τ : ℂ)) * b j * uLp τ := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg uLp] with τ hτ
      rw [hτ, Pi.neg_apply, mul_neg]
    rw [hneg, ← huLp j]

end MinimalAndBoas

end

end Papers.arxiv_0906_3303
