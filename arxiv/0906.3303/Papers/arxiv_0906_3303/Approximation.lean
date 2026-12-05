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

public import PaperLib.Analysis.Fourier.HeatExponentialBiorthogonal
public import Papers.arxiv_0906_3303.HeatExponentials
public import Papers.arxiv_0906_3303.NullControllability

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbation of Strongly Minimal Sequences and Diagonal $\ell^2$ Controllability

Formalizes Section 4 of B. Shklyar, *"On Zero Controllability of Evolution Equations"*
(`arXiv:0906.3303v1`, `main.tex:755-1054`), under standard Lean axioms:

- **Synthesis perturbation stability (`theorem4_1`)**: if `x : ℕ → H` is strongly minimal in a
  complex inner-product space and `y : ℕ → H` satisfies the relative finite-synthesis bound
  `‖∑_{j < n} c_j (y_j - x_j)‖ ≤ q ‖∑_{j < n} c_j x_j‖` for all `n` and `c` with `0 ≤ q < 1`,
  then `y` is strongly minimal.
- **Diagonal $\ell^2(\mathbb{N}, \mathbb{C})$ control system**: diagonal semigroup
  `diagLpSemigroup`, adjoint basis eigenvectors `diagAdjointEigenvector`, coordinate mild
  trajectory `diagCoordSolution` of `(4.9)`, exact null-controllability predicate
  `IsDiagExactNullControllable` matching Definition 4.1 (`x_k(t) = 0` for all `t ≥ t₁`), and
  equivalence with the moment problem (`isDiagExactNullControllable_iff_moment`) and strong
  minimality of `{expMomentVec t₂ (lam k) 1}_{k ∈ ℕ}`
  (`isDiagExactNullControllable_iff_isStronglyMinimal`).
- **Asymptotic $O(1/k)$ eigenvalue perturbations**: the perturbation kernel integral
  `perturbationIntegral` (`M(t₂)`), its right-hand limit `0` as `t₂ → 0⁺`
  (`tendsto_perturbationIntegral_nhdsGT_zero`) and as `C → 0⁺`
  (`tendsto_perturbationIntegral_const_nhdsGE_zero`), the Cauchy–Schwarz synthesis bound
  `perturbation_synthesis_bound`, and the repaired perturbation controllability theorem
  `repairedProposition4_1` (together with small-perturbation unconditional corollary
  `repairedProposition4_1_exists_perturbation_bound`).
- **Counterexample for fixed cutoff and concrete parabolic unbounded-input instantiation**:
  `counterexample_prop4_1_fixed_cutoff` refuting unconditional invariance under arbitrary
  `O(1/k)` perturbations at fixed cutoff `t₂` (even as `t₁ → ∞`), and concrete instantiation of
  the extrapolated heat semigroup `λ_n = -((n + 1)π)²` on `ℓ²(ℕ, ℂ)` with singular unit-weight
  input `parabolicUnitInput ∉ range embedCLM`, admissibility
  `isAdmissibleControl_parabolicUnitInput`, Riesz-basis eigenvectors `isRieszBasis_lpSingle`, and
  abstract exact null-controllability `isExactNullControllable_parabolicUnitInput` via
  `theorem3_3_zero` (`exists_parabolic_diag_extrapolation_witness`).

## Main declarations

- `Papers.arxiv_0906_3303.theorem4_1`
- `Papers.arxiv_0906_3303.diagLpSemigroup`, `isComplexLinear_diagLpSemigroup`,
  `diagAdjointEigenvector`, `complexAdjointGenerator_diagAdjointEigenvector`
- `Papers.arxiv_0906_3303.diagCoordSolution`, `IsDiagExactNullControllable`,
  `isDiagExactNullControllable_iff_moment`, `isDiagExactNullControllable_iff_isStronglyMinimal`
- `Papers.arxiv_0906_3303.perturbationIntegral`, `tendsto_perturbationIntegral_nhdsGT_zero`,
  `perturbation_synthesis_bound`
- `Papers.arxiv_0906_3303.repairedProposition4_1`,
  `repairedProposition4_1_exists_perturbation_bound`, `counterexample_prop4_1_fixed_cutoff`
- `Papers.arxiv_0906_3303.parabolicDiagEigenvalue`,
  `isDiagExactNullControllable_parabolicDiagEigenvalue`, `parabolicUnitInput`,
  `isAdmissibleControl_parabolicUnitInput`, `isExactNullControllable_parabolicUnitInput`,
  `exists_parabolic_diag_extrapolation_witness`

## Source correspondence

From `main.tex` (`arXiv:0906.3303v1`, Section 4):

- Theorem 4.1 (eqs. `(4.1)–(4.8)`, `main.tex:761-845`): `theorem4_1` (note that
  the prose assumption that `{P_n y_j - x_j}` is linearly independent in `main.tex:764-765` is
  unused in `(4.2)–(4.8)` and omitted).
- Definition 4.1 (eqs. `(4.9)–(4.13)`, `main.tex:896-964`): `diagLpSemigroup`,
  `diagAdjointEigenvector`, `diagCoordSolution`, `IsDiagExactNullControllable`,
  `isDiagExactNullControllable_iff_moment`, `isDiagExactNullControllable_iff_isStronglyMinimal`,
  `parabolicUnitInput`, `isAdmissibleControl_parabolicUnitInput`,
  `isExactNullControllable_parabolicUnitInput`.
- Eq. `(4.14)` (`main.tex:1005-1009`): `perturbationIntegral`,
  `tendsto_perturbationIntegral_nhdsGT_zero`.
- Eqs. `(4.15)–(4.17)` (`main.tex:1012-1039`): `perturbation_synthesis_bound`.
- Proposition 1 (Section 4.1, `main.tex:983-1054`): `repairedProposition4_1`,
  `repairedProposition4_1_exists_perturbation_bound`, `counterexample_prop4_1_fixed_cutoff`.

## Formalization notes

In Proposition 1 (Section 4.1, `main.tex:983-1054`), `M(t₂)` depends only on `t₂` (so
`lim_{t₁ → ∞} M(t₂) = 0` in `main.tex:1035-1036` is a typographical slip for `t₂ → 0⁺`), while
an arbitrary `O(1/k)` perturbation `μ_k = λ_k + O(1/k)` can create eigenvalue collisions
(`μ_0 = μ_1`) destroying controllability for all `(t₁', t₂)`
(`counterexample_prop4_1_fixed_cutoff`). As noted at the end of the source proof
(`main.tex:1045-1053`), controllability of the perturbed system holds whenever `M(t₂') < α²`
with `t₂' ≥ t₂` (`repairedProposition4_1`), which is satisfied at `t₂' = t₂` for all
sufficiently small perturbation constants `C ≥ 0`
(`repairedProposition4_1_exists_perturbation_bound`). See `Papers/arxiv_0906_3303/README.md`
(`## Formalization Notes`).
-/

open scoped BigOperators ENNReal InnerProductSpace Real Topology
open MeasureTheory Filter OperatorSemigroup TauCeti.Semigroups

namespace Papers.arxiv_0906_3303

@[expose] public section

/-! ### Perturbation stability of strongly minimal sequences -/

section SynthesisPerturbation

/-- If `x : ℕ → H` is strongly minimal in a complex inner-product space and `y : ℕ → H` satisfies
`‖∑ j ∈ Finset.range n, c j • (y j - x j)‖ ≤ q * ‖∑ j ∈ Finset.range n, c j • x j‖` for all
`n : ℕ` and `c : ℕ → ℂ` with `0 ≤ q < 1`, then `y` is also strongly minimal. -/
theorem theorem4_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : ℕ → H} {q : ℝ}
    (hx : InnerProductSpace.IsStronglyMinimal ℂ x)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpert : ∀ (n : ℕ) (c : ℕ → ℂ),
      ‖∑ j ∈ Finset.range n, c j • (y j - x j)‖ ≤
        q * ‖∑ j ∈ Finset.range n, c j • x j‖) :
    InnerProductSpace.IsStronglyMinimal ℂ y := by
  classical
  refine hx.perturbation_of_synthesis_bound hq0 hq1 fun s c ↦ ?_
  let n : ℕ := s.sup id + 1
  let c' : ℕ → ℂ := fun j ↦ if j ∈ s then c j else 0
  have hsub : s ⊆ Finset.range n := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have hsum_x : ∑ j ∈ Finset.range n, c' j • x j = ∑ j ∈ s, c j • x j := by
    have heq : ∑ j ∈ Finset.range n, c' j • x j =
        ∑ j ∈ Finset.range n, if j ∈ s then c j • x j else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hjs : j ∈ s <;> simp [c', hjs]
    rw [heq, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  have hsum_diff : ∑ j ∈ Finset.range n, c' j • (y j - x j) =
      -(∑ j ∈ s, c j • (x j - y j)) := by
    have heq : ∑ j ∈ Finset.range n, c' j • (y j - x j) =
        ∑ j ∈ Finset.range n, if j ∈ s then c j • (y j - x j) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hjs : j ∈ s <;> simp [c', hjs]
    rw [heq, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_neg, neg_sub]
  have hp := hpert n c'
  rwa [hsum_x, hsum_diff, norm_neg] at hp

end SynthesisPerturbation

/-! ### Diagonal $\ell^2(\mathbb{N}, \mathbb{C})$ control system -/

section DiagonalSystem

/-- Diagonal strongly continuous multiplication semigroup on `ℓ²(ℕ, ℂ)` associated to eigenvalues
`lam : ℕ → ℂ` with real parts bounded above by `γ`, acting coordinatewise as
`(S(t) x)_k = exp(lam k * t) * x_k`. -/
noncomputable def diagLpSemigroup (lam : ℕ → ℂ) {γ : ℝ}
    (hγ : ∀ k : ℕ, (lam k).re ≤ γ) :=
  ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam ⟨γ, hγ⟩

/-- Definitional unfolding of `diagLpSemigroup`. -/
theorem diagLpSemigroup_def (lam : ℕ → ℂ) {γ : ℝ}
    (hγ : ∀ k : ℕ, (lam k).re ≤ γ) :
    diagLpSemigroup lam hγ =
      ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam ⟨γ, hγ⟩ := rfl

/-- Complex linearity of `diagLpSemigroup`. -/
theorem isComplexLinear_diagLpSemigroup (lam : ℕ → ℂ) {γ : ℝ}
    (hγ : ∀ k : ℕ, (lam k).re ≤ γ) :
    (diagLpSemigroup lam hγ).IsComplexLinear :=
  isComplexLinear_ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top lam ⟨γ, hγ⟩

/-- Exponential growth bound `(γ, 1)` for `diagLpSemigroup lam hγ`. -/
theorem diagLpSemigroup_hasGrowthBound (lam : ℕ → ℂ) {γ : ℝ}
    (hγ : ∀ k : ℕ, (lam k).re ≤ γ) :
    (diagLpSemigroup lam hγ).HasGrowthBound γ 1 :=
  ofLpComplexMultiplication_hasGrowthBound ENNReal.ofNat_ne_top lam ⟨γ, hγ⟩ hγ

/-- The `k`-th standard unit basis vector `lp.single 2 k 1` viewed as an element of the Hilbert
adjoint generator domain of `diagLpSemigroup lam hγ`. -/
noncomputable def diagAdjointEigenvector (lam : ℕ → ℂ) {γ : ℝ}
    (hγ : ∀ k : ℕ, (lam k).re ≤ γ) (k : ℕ) :
    ((diagLpSemigroup lam hγ).complexAdjointGenerator
      (isComplexLinear_diagLpSemigroup lam hγ)).domain :=
  ⟨lp.single 2 k 1,
    single_mem_complexAdjointGenerator_ofLpComplexMultiplication lam ⟨γ, hγ⟩ k 1⟩

/-- Definitional unfolding of `diagAdjointEigenvector`. -/
theorem diagAdjointEigenvector_def (lam : ℕ → ℂ) {γ : ℝ}
    (hγ : ∀ k : ℕ, (lam k).re ≤ γ) (k : ℕ) :
    diagAdjointEigenvector lam hγ k =
      ⟨lp.single 2 k 1,
        single_mem_complexAdjointGenerator_ofLpComplexMultiplication lam ⟨γ, hγ⟩ k 1⟩ := rfl

/-- Underlying `ℓ²(ℕ, ℂ)` vector of `diagAdjointEigenvector lam hγ k`. -/
@[simp, grind =]
theorem coe_diagAdjointEigenvector (lam : ℕ → ℂ) {γ : ℝ}
    (hγ : ∀ k : ℕ, (lam k).re ≤ γ) (k : ℕ) :
    (diagAdjointEigenvector lam hγ k : lp (fun _ : ℕ ↦ ℂ) 2) = lp.single 2 k 1 := rfl

/-- `diagAdjointEigenvector lam hγ k` is an eigenvector of the Hilbert adjoint generator of
`diagLpSemigroup lam hγ` with eigenvalue `star (lam k)`. -/
@[simp]
theorem complexAdjointGenerator_diagAdjointEigenvector (lam : ℕ → ℂ) {γ : ℝ}
    (hγ : ∀ k : ℕ, (lam k).re ≤ γ) (k : ℕ) :
    (diagLpSemigroup lam hγ).complexAdjointGenerator
      (isComplexLinear_diagLpSemigroup lam hγ)
      (diagAdjointEigenvector lam hγ k) =
      star (lam k) • (diagAdjointEigenvector lam hγ k : lp (fun _ : ℕ ↦ ℂ) 2) :=
  ofLpComplexMultiplication_complexAdjointGenerator_single lam ⟨γ, hγ⟩ k

/-- Coordinatewise mild trajectory
`x_k(t) = exp(lam k * t) * x₀_k + ∫ τ in (0, t], exp(lam k * (t - τ)) * u(τ)`
of the diagonal scalar-input ODE system `x_k'(t) = lam k * x_k(t) + u(t)`, `x_k(0) = x₀_k`. -/
noncomputable def diagCoordSolution (lam : ℕ → ℂ) (x₀ : lp (fun _ : ℕ ↦ ℂ) 2)
    (u : ℝ → ℂ) (t : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (lam k * (t : ℂ)) * (x₀ : ℕ → ℂ) k +
    ∫ τ in Set.Ioc 0 t, Complex.exp (lam k * ((t - τ : ℝ) : ℂ)) * u τ

/-- Definitional unfolding of `diagCoordSolution`. -/
theorem diagCoordSolution_def (lam : ℕ → ℂ) (x₀ : lp (fun _ : ℕ ↦ ℂ) 2)
    (u : ℝ → ℂ) (t : ℝ) (k : ℕ) :
    diagCoordSolution lam x₀ u t k =
      Complex.exp (lam k * (t : ℂ)) * (x₀ : ℕ → ℂ) k +
        ∫ τ in Set.Ioc 0 t, Complex.exp (lam k * ((t - τ : ℝ) : ℂ)) * u τ := rfl

/-- Pointwise evaluation of `diagCoordSolution`. -/
@[simp, grind =]
theorem diagCoordSolution_apply (lam : ℕ → ℂ) (x₀ : lp (fun _ : ℕ ↦ ℂ) 2)
    (u : ℝ → ℂ) (t : ℝ) (k : ℕ) :
    diagCoordSolution lam x₀ u t k =
      Complex.exp (lam k * (t : ℂ)) * (x₀ : ℕ → ℂ) k +
        ∫ τ in Set.Ioc 0 t, Complex.exp (lam k * ((t - τ : ℝ) : ℂ)) * u τ := rfl

private lemma diagCoordSolution_eq_mul_of_le (lam : ℕ → ℂ) (x₀ : lp (fun _ : ℕ ↦ ℂ) 2)
    {u : ℝ → ℂ} {t₂ t : ℝ} (ht₂0 : 0 ≤ t₂) (ht₂t : t₂ ≤ t)
    (hu_mem : MemLp u 2 (volume.restrict (Set.Icc 0 t₂)))
    (hu_zero : ∀ᵐ τ ∂(volume.restrict (Set.Ici t₂)), u τ = 0) (k : ℕ) :
    diagCoordSolution lam x₀ u t k =
      Complex.exp (lam k * (t : ℂ)) *
        ((x₀ : ℕ → ℂ) k +
          ∫ τ in Set.Ioc 0 t₂, Complex.exp (-lam k * (τ : ℂ)) * u τ) := by
  have hu_ioc_t : MemLp u 2 (volume.restrict (Set.Ioc 0 t)) :=
    memLp_Ioc_of_memLp_Icc_of_ae_zero_Ici hu_mem hu_zero
  let g : ℝ → ℂ := fun τ ↦ Complex.exp (-lam k * (τ : ℂ))
  have hg_cont : Continuous g := by fun_prop
  have hint_fn : IntegrableOn (fun τ : ℝ ↦ g τ * u τ) (Set.Ioc 0 t) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    have hbnd : ∀ᵐ τ ∂(volume.restrict (Set.Ioc 0 t)), ‖g τ‖ ≤ M :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun τ hτ ↦ hM τ ⟨hτ.1.le, hτ.2⟩)
    exact (hu_ioc_t.integrable one_le_two).bdd_mul hg_cont.aestronglyMeasurable hbnd
  have hpull :
      (∫ τ in Set.Ioc 0 t, Complex.exp (lam k * ((t - τ : ℝ) : ℂ)) * u τ) =
        Complex.exp (lam k * (t : ℂ)) * ∫ τ in Set.Ioc 0 t, g τ * u τ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    have hexp : Complex.exp (lam k * ((t - τ : ℝ) : ℂ)) =
        Complex.exp (lam k * (t : ℂ)) * g τ := by
      dsimp [g]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, mul_assoc]
  have hsplit :
      (∫ τ in Set.Ioc 0 t, g τ * u τ) =
        (∫ τ in Set.Ioc 0 t₂, g τ * u τ) + (∫ τ in Set.Ioc t₂ t, g τ * u τ) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc ht₂0 ht₂t]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1)
      measurableSet_Ioc
      (hint_fn.mono_set (Set.Ioc_subset_Ioc_right ht₂t))
      (hint_fn.mono_set (Set.Ioc_subset_Ioc_left ht₂0))
  have htail : (∫ τ in Set.Ioc t₂ t, g τ * u τ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hae_ici : ∀ᵐ τ ∂(volume : Measure ℝ), t₂ ≤ τ → u τ = 0 :=
      (ae_restrict_iff' measurableSet_Ici).mp hu_zero
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hae_ici] with τ hτ hτ_mem
    rw [hτ hτ_mem.1.le, mul_zero]; rfl
  rw [diagCoordSolution_apply, hpull, hsplit, htail, add_zero, mul_add]

/-- Exact null-controllability of the diagonal scalar-input `ℓ²(ℕ, ℂ)` evolution system
`x_k'(t) = lam k * x_k(t) + u(t)` on `[0, t₁]` by `L²` controls vanishing after time `t₂`
(`0 ≤ t₂ ≤ t₁`): every initial state `x₀ ∈ ℓ²(ℕ, ℂ)` admits a control `u : ℝ → ℂ` in
`L²([0, t₂], ℂ)` vanishing almost everywhere on `[t₂, ∞)` such that the mild trajectory
`diagCoordSolution lam x₀ u t k = 0` for all `t ≥ t₁` and all `k ∈ ℕ`. -/
def IsDiagExactNullControllable (lam : ℕ → ℂ) (t₁ t₂ : ℝ) : Prop :=
  0 ≤ t₂ ∧ t₂ ≤ t₁ ∧
    ∀ x₀ : lp (fun _ : ℕ ↦ ℂ) 2,
      ∃ u : ℝ → ℂ,
        MemLp u 2 (volume.restrict (Set.Icc 0 t₂)) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ici t₂)), u t = 0) ∧
        ∀ t : ℝ, t₁ ≤ t → ∀ k : ℕ, diagCoordSolution lam x₀ u t k = 0

/-- Definitional unfolding of `IsDiagExactNullControllable`. -/
theorem isDiagExactNullControllable_def (lam : ℕ → ℂ) (t₁ t₂ : ℝ) :
    IsDiagExactNullControllable lam t₁ t₂ =
      (0 ≤ t₂ ∧ t₂ ≤ t₁ ∧
        ∀ x₀ : lp (fun _ : ℕ ↦ ℂ) 2,
          ∃ u : ℝ → ℂ,
            MemLp u 2 (volume.restrict (Set.Icc 0 t₂)) ∧
            (∀ᵐ t ∂(volume.restrict (Set.Ici t₂)), u t = 0) ∧
            ∀ t : ℝ, t₁ ≤ t → ∀ k : ℕ, diagCoordSolution lam x₀ u t k = 0) := rfl

/-- Logical unfolding of `IsDiagExactNullControllable`. -/
@[simp, grind =]
theorem isDiagExactNullControllable_iff {lam : ℕ → ℂ} {t₁ t₂ : ℝ} :
    IsDiagExactNullControllable lam t₁ t₂ ↔
      0 ≤ t₂ ∧ t₂ ≤ t₁ ∧
        ∀ x₀ : lp (fun _ : ℕ ↦ ℂ) 2,
          ∃ u : ℝ → ℂ,
            MemLp u 2 (volume.restrict (Set.Icc 0 t₂)) ∧
            (∀ᵐ t ∂(volume.restrict (Set.Ici t₂)), u t = 0) ∧
            ∀ t : ℝ, t₁ ≤ t → ∀ k : ℕ, diagCoordSolution lam x₀ u t k = 0 := Iff.rfl

/-- Moment-problem reduction for the diagonal `ℓ²(ℕ, ℂ)` system:
`IsDiagExactNullControllable lam t₁ t₂` holds if and only if `0 ≤ t₂ ≤ t₁` and every
`x₀ ∈ ℓ²(ℕ, ℂ)` admits `uLp ∈ L²([0, t₂], ℂ)` solving
`x₀_k = - ∫ τ in [0, t₂], exp (-lam k * τ) * uLp τ` for all `k ∈ ℕ`. -/
theorem isDiagExactNullControllable_iff_moment (lam : ℕ → ℂ) (t₁ t₂ : ℝ) :
    IsDiagExactNullControllable lam t₁ t₂ ↔
      0 ≤ t₂ ∧ t₂ ≤ t₁ ∧
        ∀ x₀ : lp (fun _ : ℕ ↦ ℂ) 2,
          ∃ uLp : Lp ℂ 2 (volume.restrict (Set.Icc 0 t₂)),
            ∀ k : ℕ,
              (x₀ : ℕ → ℂ) k =
                - ∫ τ in Set.Icc 0 t₂, Complex.exp (-lam k * (τ : ℂ)) * uLp τ := by
  rw [isDiagExactNullControllable_iff]
  refine and_congr_right fun ht₂0 ↦ and_congr_right fun ht₂₁ ↦ ⟨fun h x₀ ↦ ?_, fun h x₀ ↦ ?_⟩
  · obtain ⟨u, hu_mem, hu_zero, hsol⟩ := h x₀
    let uLp := hu_mem.toLp u
    refine ⟨uLp, fun k ↦ ?_⟩
    have hzero := hsol t₁ le_rfl k
    rw [diagCoordSolution_eq_mul_of_le lam x₀ ht₂0 ht₂₁ hu_mem hu_zero k] at hzero
    have hsum_zero :
        (x₀ : ℕ → ℂ) k + ∫ τ in Set.Ioc 0 t₂, Complex.exp (-lam k * (τ : ℂ)) * u τ = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (Complex.exp_ne_zero _)
    have hhead :
        (∫ τ in Set.Ioc 0 t₂, Complex.exp (-lam k * (τ : ℂ)) * u τ) =
          ∫ τ in Set.Icc 0 t₂, Complex.exp (-lam k * (τ : ℂ)) * uLp τ := by
      rw [restrict_Ioc_eq_restrict_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hu_mem.coeFn_toLp] with τ hτ
      dsimp [uLp]; rw [hτ]
    rw [hhead] at hsum_zero
    exact eq_neg_of_add_eq_zero_left hsum_zero
  · obtain ⟨uLp, huLp⟩ := h x₀
    let u : ℝ → ℂ := (Set.Icc 0 t₂).indicator (uLp : ℝ → ℂ)
    have hu_ae : u =ᵐ[volume.restrict (Set.Icc 0 t₂)] (uLp : ℝ → ℂ) :=
      (ae_restrict_iff' measurableSet_Icc).mpr
        (ae_of_all _ fun τ hτ ↦ Set.indicator_of_mem hτ (uLp : ℝ → ℂ))
    have hu_mem : MemLp u 2 (volume.restrict (Set.Icc 0 t₂)) :=
      (Lp.memLp uLp).ae_eq hu_ae.symm
    have hu_zero : ∀ᵐ t ∂(volume.restrict (Set.Ici t₂)), u t = 0 := by
      refine (ae_restrict_iff' measurableSet_Ici).mpr ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t₂)] with t ht_ne ht_ici
      exact Set.indicator_of_notMem
        (fun hmem : t ∈ Set.Icc 0 t₂ ↦ ht_ne (le_antisymm hmem.2 ht_ici)) (uLp : ℝ → ℂ)
    refine ⟨u, hu_mem, hu_zero, fun t ht k ↦ ?_⟩
    rw [diagCoordSolution_eq_mul_of_le lam x₀ ht₂0 (ht₂₁.trans ht) hu_mem hu_zero k]
    have hhead :
        (∫ τ in Set.Ioc 0 t₂, Complex.exp (-lam k * (τ : ℂ)) * u τ) =
          ∫ τ in Set.Icc 0 t₂, Complex.exp (-lam k * (τ : ℂ)) * uLp τ := by
      rw [restrict_Ioc_eq_restrict_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae] with τ hτ
      rw [hτ]
    rw [hhead, huLp k, neg_add_cancel, mul_zero]

/-- Exact null-controllability of the diagonal `ℓ²(ℕ, ℂ)` system on `[0, t₁]` with control cutoff
`t₂` holds if and only if `0 ≤ t₂ ≤ t₁` and the exponential family
`{expMomentVec t₂ (lam k) 1}_{k ∈ ℕ}` is strongly minimal in `L²([0, t₂], ℂ)`. -/
theorem isDiagExactNullControllable_iff_isStronglyMinimal
    (lam : ℕ → ℂ) (t₁ t₂ : ℝ) :
    IsDiagExactNullControllable lam t₁ t₂ ↔
      0 ≤ t₂ ∧ t₂ ≤ t₁ ∧
        InnerProductSpace.IsStronglyMinimal ℂ (fun k : ℕ ↦ expMomentVec t₂ (lam k) 1) := by
  rw [isDiagExactNullControllable_iff_moment,
    isStronglyMinimal_expMomentVec_iff_neg_integral_moment]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h c hc ↦ ?_, fun h x₀ ↦ ?_⟩
  · have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    let x₀ : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ⟨c, (memℓp_gen_iff h2).mpr (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hc)⟩
    obtain ⟨uLp, huLp⟩ := h x₀
    exact ⟨uLp, fun k ↦ by simpa only [mul_one] using huLp k⟩
  · have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hx₀ : Summable (fun k : ℕ ↦ ‖(x₀ : ℕ → ℂ) k‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x₀).summable h2
    obtain ⟨uLp, huLp⟩ := h (x₀ : ℕ → ℂ) hx₀
    exact ⟨uLp, fun k ↦ by simpa only [mul_one] using huLp k⟩

end DiagonalSystem

/-! ### Perturbation integral $M(t_2)$ and $O(1/k)$ synthesis bound -/

section PerturbationIntegral

private lemma summable_inv_nat_add_one_sq :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
  have hs : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact hs.congr fun k ↦ by push_cast; rfl

private lemma real_exp_sub_one_le_exp_mul {y B : ℝ} (hy : 0 ≤ y) (hyB : y ≤ B) :
    0 ≤ Real.exp y - 1 ∧ Real.exp y - 1 ≤ Real.exp B * y := by
  refine ⟨sub_nonneg.mpr (Real.one_le_exp hy), ?_⟩
  have h1 : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
  have h2 : Real.exp y * (1 - Real.exp (-y)) = Real.exp y - 1 := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp y - 1
      = Real.exp y * (1 - Real.exp (-y)) := h2.symm
    _ ≤ Real.exp y * y := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg y)
    _ ≤ Real.exp B * y :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hyB) hy

private lemma complex_norm_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  let termC : ℕ → ℂ := fun m ↦ z ^ m / (Nat.factorial m : ℂ)
  let termR : ℕ → ℝ := fun m ↦ ‖z‖ ^ m / (Nat.factorial m : ℝ)
  have hsumC : HasSum termC (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) z).hasSum
  have hsumR : HasSum termR (Real.exp ‖z‖) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (𝔸 := ℝ) ‖z‖).hasSum
  have hshiftC : HasSum (fun m : ℕ ↦ termC (m + 1)) (Complex.exp z - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hsumC
    simpa [termC] using h
  have hshiftR : HasSum (fun m : ℕ ↦ termR (m + 1)) (Real.exp ‖z‖ - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hsumR
    simpa [termR] using h
  have hnorm_eq : ∀ m : ℕ, ‖termC (m + 1)‖ = termR (m + 1) := fun m ↦ by
    simp [termC, termR, norm_pow]
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖termC (m + 1)‖) :=
    hshiftR.summable.congr fun m ↦ (hnorm_eq m).symm
  calc ‖Complex.exp z - 1‖
      = ‖∑' m : ℕ, termC (m + 1)‖ := by rw [← hshiftC.tsum_eq]
    _ ≤ ∑' m : ℕ, ‖termC (m + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' m : ℕ, termR (m + 1) := tsum_congr hnorm_eq
    _ = Real.exp ‖z‖ - 1 := hshiftR.tsum_eq

private lemma exp_perturbation_term_sq_le {C R t : ℝ} (hC : 0 ≤ C) (ht0 : 0 ≤ t) (htR : t ≤ R)
    (k : ℕ) :
    (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2 ≤
      (Real.exp (C * R) * (C * R)) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hR : 0 ≤ R := ht0.trans htR
  have hy0 : 0 ≤ C * t / ((k : ℝ) + 1) := by positivity
  have hy_le_CRk : C * t / ((k : ℝ) + 1) ≤ C * R / ((k : ℝ) + 1) := by gcongr
  have hyB : C * t / ((k : ℝ) + 1) ≤ C * R :=
    hy_le_CRk.trans (div_le_self (by positivity) hk1)
  obtain ⟨hsub_nn, hsub_le⟩ := real_exp_sub_one_le_exp_mul hy0 hyB
  have hstep : Real.exp (C * t / ((k : ℝ) + 1)) - 1 ≤
      Real.exp (C * R) * (C * R) / ((k : ℝ) + 1) := by
    calc Real.exp (C * t / ((k : ℝ) + 1)) - 1
        ≤ Real.exp (C * R) * (C * t / ((k : ℝ) + 1)) := hsub_le
      _ ≤ Real.exp (C * R) * (C * R / ((k : ℝ) + 1)) := by gcongr
      _ = Real.exp (C * R) * (C * R) / ((k : ℝ) + 1) := by ring
  calc (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2
      ≤ (Real.exp (C * R) * (C * R) / ((k : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ hsub_nn hstep 2
    _ = (Real.exp (C * R) * (C * R)) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
        rw [div_pow, div_eq_mul_inv, one_div]

private lemma summable_exp_perturbation_sq {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) :
    Summable (fun k : ℕ ↦ (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2) :=
  (summable_inv_nat_add_one_sq.mul_left ((Real.exp (C * t) * (C * t)) ^ 2)).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) (exp_perturbation_term_sq_le hC ht le_rfl)

private lemma continuousOn_tsum_exp_perturbation_sq {C R : ℝ} (hC : 0 ≤ C) :
    ContinuousOn
      (fun t : ℝ ↦ ∑' k : ℕ, (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2)
      (Set.Icc 0 R) := by
  rcases lt_or_ge R 0 with hRneg | hR0
  · have hemp : Set.Icc (0 : ℝ) R = ∅ := Set.Icc_eq_empty (not_le.mpr hRneg)
    rw [hemp]
    exact continuousOn_empty _
  · have hu : Summable (fun k : ℕ ↦
        (Real.exp (C * R) * (C * R)) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2)) :=
      summable_inv_nat_add_one_sq.mul_left _
    refine continuousOn_tsum (fun k ↦ Continuous.continuousOn (by fun_prop)) hu fun k t ht ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact exp_perturbation_term_sq_le hC ht.1 ht.2 k

/-- Perturbation integral
`M(t₂) = ∫ t in [0, t₂], exp(2 γ t) * ∑' k : ℕ, (exp(C t / (k + 1)) - 1) ^ 2` bounding the
finite synthesis perturbation error between diagonal exponential families under
`‖μ k - lam k‖ ≤ C / (k + 1)`. -/
noncomputable def perturbationIntegral (γ C t₂ : ℝ) : ℝ :=
  ∫ t in Set.Icc 0 t₂,
    Real.exp (2 * γ * t) * ∑' k : ℕ, (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2

/-- Definitional unfolding of `perturbationIntegral`. -/
theorem perturbationIntegral_def (γ C t₂ : ℝ) :
    perturbationIntegral γ C t₂ =
      ∫ t in Set.Icc 0 t₂,
        Real.exp (2 * γ * t) * ∑' k : ℕ, (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2 := rfl

private lemma integrableOn_perturbationIntegrand (γ : ℝ) {C : ℝ} (hC : 0 ≤ C) (t₂ : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (2 * γ * t) * ∑' k : ℕ, (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2)
      (Set.Icc 0 t₂) volume :=
  ((Continuous.continuousOn (by fun_prop)).mul
    (continuousOn_tsum_exp_perturbation_sq hC)).integrableOn_compact isCompact_Icc

/-- Nonnegativity of `perturbationIntegral γ C t₂` for all `γ, C, t₂ : ℝ`. -/
theorem perturbationIntegral_nonneg (γ C t₂ : ℝ) :
    0 ≤ perturbationIntegral γ C t₂ :=
  setIntegral_nonneg measurableSet_Icc fun _ _ ↦
    mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)

private lemma perturbationIntegral_le_cubic_bound (γ : ℝ) {C t₂ R : ℝ}
    (hC : 0 ≤ C) (ht₂0 : 0 ≤ t₂) (ht₂R : t₂ ≤ R) :
    perturbationIntegral γ C t₂ ≤
      t₂ * Real.exp (2 * max γ 0 * R) *
        ((Real.exp (C * R) * (C * R)) ^ 2 * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) := by
  let K : ℝ := Real.exp (2 * max γ 0 * R) *
    ((Real.exp (C * R) * (C * R)) ^ 2 * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2)
  have hpt : ∀ t ∈ Set.Icc 0 t₂,
      Real.exp (2 * γ * t) * (∑' k : ℕ, (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2) ≤ K := by
    intro t ht
    have htR : t ≤ R := ht.2.trans ht₂R
    have hexp_le : Real.exp (2 * γ * t) ≤ Real.exp (2 * max γ 0 * R) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 2 * γ * t ≤ 2 * max γ 0 * t :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left γ 0]) ht.1
      have h2 : 2 * max γ 0 * t ≤ 2 * max γ 0 * R :=
        mul_le_mul_of_nonneg_left htR (by positivity)
      exact h1.trans h2
    have htsum_le : (∑' k : ℕ, (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2) ≤
        (Real.exp (C * R) * (C * R)) ^ 2 * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := by
      rw [← tsum_mul_left]
      exact (summable_exp_perturbation_sq hC ht.1).tsum_le_tsum
        (exp_perturbation_term_sq_le hC ht.1 htR)
        (summable_inv_nat_add_one_sq.mul_left _)
    exact mul_le_mul hexp_le htsum_le (tsum_nonneg fun _ ↦ sq_nonneg _) (Real.exp_nonneg _)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ K) (Set.Icc 0 t₂) volume :=
    (continuousOn_const).integrableOn_compact isCompact_Icc
  have hmono := setIntegral_mono_on (integrableOn_perturbationIntegrand γ hC t₂)
    hint_const measurableSet_Icc hpt
  have hconst_val : (∫ _ in Set.Icc 0 t₂, K) = t₂ * K := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le ht₂0, sub_zero, smul_eq_mul]
  rw [perturbationIntegral_def]
  exact hmono.trans_eq (by rw [hconst_val]; dsimp [K]; ring)

/-- Right-hand limit `lim_{t₂ → 0⁺} M(t₂) = 0` for any real strip bound `γ` and `C ≥ 0`. -/
theorem tendsto_perturbationIntegral_nhdsGT_zero {γ C : ℝ} (hC : 0 ≤ C) :
    Tendsto (perturbationIntegral γ C) (𝓝[>] 0) (𝓝 0) := by
  let M₀ : ℝ := Real.exp (2 * max γ 0 * 1) *
    ((Real.exp (C * 1) * (C * 1)) ^ 2 * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2)
  have hid : Tendsto (fun t₂ : ℝ ↦ t₂) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hupper_tend : Tendsto (fun t₂ : ℝ ↦ t₂ * M₀) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul_const M₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
    (Eventually.of_forall (perturbationIntegral_nonneg γ C)) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t₂ ht₂
  simpa only [M₀, mul_assoc] using perturbationIntegral_le_cubic_bound γ hC ht₂.1.le ht₂.2

/-- Small-perturbation limit `lim_{C → 0⁺} M(t₂) = 0` for any fixed `γ : ℝ` and `t₂ ≥ 0`. -/
theorem tendsto_perturbationIntegral_const_nhdsGE_zero {γ t₂ : ℝ} (ht₂ : 0 ≤ t₂) :
    Tendsto (fun C : ℝ ↦ perturbationIntegral γ C t₂) (𝓝[≥] 0) (𝓝 0) := by
  let S₀ : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  let g : ℝ → ℝ := fun C ↦
    t₂ * Real.exp (2 * max γ 0 * t₂) * ((Real.exp (C * t₂) * (C * t₂)) ^ 2 * S₀)
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hg_tend : Tendsto g (𝓝[≥] (0 : ℝ)) (𝓝 (g 0)) :=
    (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [hg0] at hg_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tend
    (Eventually.of_forall fun C ↦ perturbationIntegral_nonneg γ C t₂) ?_
  filter_upwards [self_mem_nhdsWithin] with C (hC : 0 ≤ C)
  exact perturbationIntegral_le_cubic_bound γ hC ht₂ le_rfl

private lemma lp_two_norm_sq_eq_integral_of_ae {a : ℝ}
    (u : Lp ℂ 2 (volume.restrict (Set.Icc 0 a))) {f : ℝ → ℂ}
    (hhae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 a)] f) :
    ‖u‖ ^ 2 = ∫ t in Set.Icc 0 a, ‖f t‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  rw [h1, L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  refine integral_congr_ae ?_
  filter_upwards [hhae] with t ht
  rw [inner_self_eq_norm_sq (𝕜 := ℂ) ((u : ℝ → ℂ) t), ht]

private lemma coeFn_sum_smul_sub_expMomentVec (t₂ : ℝ) (lam μ : ℕ → ℂ) (n : ℕ) (c : ℕ → ℂ) :
    ((∑ k ∈ Finset.range n, c k • (expMomentVec t₂ (μ k) 1 - expMomentVec t₂ (lam k) 1) :
        Lp ℂ 2 (volume.restrict (Set.Icc 0 t₂))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Icc 0 t₂)]
      fun t : ℝ ↦ ∑ k ∈ Finset.range n,
        c k * (Complex.exp (-μ k * (t : ℂ)) - Complex.exp (-lam k * (t : ℂ))) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc 0 t₂))] with t ht
    rw [Finset.sum_range_zero]
    exact ht
  | succ n ih =>
    let d : Lp ℂ 2 (volume.restrict (Set.Icc 0 t₂)) :=
      expMomentVec t₂ (μ n) 1 - expMomentVec t₂ (lam n) 1
    have hd_ae : (d : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 t₂)]
        fun t : ℝ ↦ Complex.exp (-μ n * (t : ℂ)) - Complex.exp (-lam n * (t : ℂ)) := by
      filter_upwards [Lp.coeFn_sub (expMomentVec t₂ (μ n) 1) (expMomentVec t₂ (lam n) 1),
        coeFn_expMomentVec t₂ (μ n) 1, coeFn_expMomentVec t₂ (lam n) 1] with t hsub h1 h2
      simp only [d, Pi.sub_apply] at hsub ⊢
      rw [hsub, h1, h2, mul_one, mul_one]
    have hsmul_ae : ((c n • d : Lp ℂ 2 _) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 t₂)]
        fun t : ℝ ↦ c n * (Complex.exp (-μ n * (t : ℂ)) - Complex.exp (-lam n * (t : ℂ))) := by
      filter_upwards [Lp.coeFn_smul (c n) d, hd_ae] with t hsm hd
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      rw [hsm, hd]
    rw [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add
        (∑ k ∈ Finset.range n, c k • (expMomentVec t₂ (μ k) 1 - expMomentVec t₂ (lam k) 1))
        (c n • d), ih, hsmul_ae] with t hadd hi hs
    simp only [Pi.add_apply] at hadd
    rw [hadd, hi, hs, Finset.sum_range_succ]

private lemma coeFn_sum_smul_expMomentVec (t₂ : ℝ) (lam : ℕ → ℂ) (n : ℕ) (c : ℕ → ℂ) :
    ((∑ k ∈ Finset.range n, c k • expMomentVec t₂ (lam k) 1 :
        Lp ℂ 2 (volume.restrict (Set.Icc 0 t₂))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Icc 0 t₂)]
      fun t : ℝ ↦ ∑ k ∈ Finset.range n, c k * Complex.exp (-lam k * (t : ℂ)) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc 0 t₂))] with t ht
    rw [Finset.sum_range_zero]
    exact ht
  | succ n ih =>
    have hsmul_ae : ((c n • expMomentVec t₂ (lam n) 1 : Lp ℂ 2 _) : ℝ → ℂ)
        =ᵐ[volume.restrict (Set.Icc 0 t₂)]
        fun t : ℝ ↦ c n * Complex.exp (-lam n * (t : ℂ)) := by
      filter_upwards [Lp.coeFn_smul (c n) (expMomentVec t₂ (lam n) 1),
        coeFn_expMomentVec t₂ (lam n) 1] with t hsm hv
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      rw [hsm, hv, mul_one]
    rw [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range n, c k • expMomentVec t₂ (lam k) 1)
        (c n • expMomentVec t₂ (lam n) 1), ih, hsmul_ae] with t hadd hi hs
    simp only [Pi.add_apply] at hadd
    rw [hadd, hi, hs, Finset.sum_range_succ]

/-- Finite synthesis bound for asymptotic `O(1/k)` eigenvalue perturbations: if
`|(lam k).re| ≤ γ` and `‖μ k - lam k‖ ≤ C / (k + 1)` with `0 ≤ t₂` and `0 ≤ C`, then
`‖∑_{k < n} c_k • (expMomentVec t₂ (μ k) 1 - expMomentVec t₂ (lam k) 1)‖² ≤
perturbationIntegral γ C t₂ * ∑_{k < n} ‖c_k‖²` for all `n : ℕ` and `c : ℕ → ℂ`. -/
theorem perturbation_synthesis_bound {lam μ : ℕ → ℂ} {γ C t₂ : ℝ}
    (_ht₂ : 0 ≤ t₂)
    (hγ : ∀ k : ℕ, |(lam k).re| ≤ γ)
    (hC : 0 ≤ C)
    (hμ : ∀ k : ℕ, ‖μ k - lam k‖ ≤ C / ((k : ℝ) + 1))
    (n : ℕ) (c : ℕ → ℂ) :
    ‖∑ k ∈ Finset.range n, c k • (expMomentVec t₂ (μ k) 1 - expMomentVec t₂ (lam k) 1)‖ ^ 2 ≤
      perturbationIntegral γ C t₂ * ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 := by
  rw [lp_two_norm_sq_eq_integral_of_ae _ (coeFn_sum_smul_sub_expMomentVec t₂ lam μ n c)]
  let f : ℝ → ℝ := fun t ↦
    ‖∑ k ∈ Finset.range n,
      c k * (Complex.exp (-μ k * (t : ℂ)) - Complex.exp (-lam k * (t : ℂ)))‖ ^ 2
  let g : ℝ → ℝ := fun t ↦
    (∑ k ∈ Finset.range n, ‖c k‖ ^ 2) *
      (Real.exp (2 * γ * t) * ∑' k : ℕ, (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2)
  have hf_int : IntegrableOn f (Set.Icc 0 t₂) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  have hg_int : IntegrableOn g (Set.Icc 0 t₂) volume :=
    (integrableOn_perturbationIntegrand γ hC t₂).const_mul _
  have hpt : ∀ t ∈ Set.Icc 0 t₂, f t ≤ g t := by
    intro t ht
    have hcs : f t ≤
        (∑ k ∈ Finset.range n, ‖c k‖ ^ 2) *
          ∑ k ∈ Finset.range n,
            ‖Complex.exp (-μ k * (t : ℂ)) - Complex.exp (-lam k * (t : ℂ))‖ ^ 2 := by
      have htri : ‖∑ k ∈ Finset.range n,
            c k * (Complex.exp (-μ k * (t : ℂ)) - Complex.exp (-lam k * (t : ℂ)))‖ ≤
          ∑ k ∈ Finset.range n,
            ‖c k‖ * ‖Complex.exp (-μ k * (t : ℂ)) - Complex.exp (-lam k * (t : ℂ))‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hterm : ∀ k : ℕ,
        ‖Complex.exp (-μ k * (t : ℂ)) - Complex.exp (-lam k * (t : ℂ))‖ ^ 2 ≤
          Real.exp (2 * γ * t) * (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2 := fun k ↦ by
      have hfac : Complex.exp (-μ k * (t : ℂ)) - Complex.exp (-lam k * (t : ℂ)) =
          Complex.exp (-lam k * (t : ℂ)) * (Complex.exp ((lam k - μ k) * (t : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; ring
      have hnorm_lam : ‖Complex.exp (-lam k * (t : ℂ))‖ ≤ Real.exp (γ * t) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre : (-lam k * (t : ℂ)).re = -(lam k).re * t := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hγ k)).1]) ht.1
      have hz_norm : ‖(lam k - μ k) * (t : ℂ)‖ ≤ C * t / ((k : ℝ) + 1) := by
        rw [norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc ‖μ k - lam k‖ * t
            ≤ (C / ((k : ℝ) + 1)) * t := mul_le_mul_of_nonneg_right (hμ k) ht.1
          _ = C * t / ((k : ℝ) + 1) := by ring
      have hnorm_diff : ‖Complex.exp ((lam k - μ k) * (t : ℂ)) - 1‖ ≤
          Real.exp (C * t / ((k : ℝ) + 1)) - 1 :=
        (complex_norm_exp_sub_one_le _).trans (sub_le_sub_right (Real.exp_le_exp.mpr hz_norm) 1)
      have hprod : ‖Complex.exp (-μ k * (t : ℂ)) - Complex.exp (-lam k * (t : ℂ))‖ ≤
          Real.exp (γ * t) * (Real.exp (C * t / ((k : ℝ) + 1)) - 1) := by
        rw [hfac, norm_mul]
        exact mul_le_mul hnorm_lam hnorm_diff (norm_nonneg _) (Real.exp_nonneg _)
      calc ‖Complex.exp (-μ k * (t : ℂ)) - Complex.exp (-lam k * (t : ℂ))‖ ^ 2
          ≤ (Real.exp (γ * t) * (Real.exp (C * t / ((k : ℝ) + 1)) - 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hprod 2
        _ = Real.exp (2 * γ * t) * (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul (γ * t) 2]
            ring_nf
    have hsum_le :
        (∑ k ∈ Finset.range n,
          ‖Complex.exp (-μ k * (t : ℂ)) - Complex.exp (-lam k * (t : ℂ))‖ ^ 2) ≤
          Real.exp (2 * γ * t) * ∑' k : ℕ, (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2 := by
      calc ∑ k ∈ Finset.range n,
            ‖Complex.exp (-μ k * (t : ℂ)) - Complex.exp (-lam k * (t : ℂ))‖ ^ 2
          ≤ ∑ k ∈ Finset.range n,
              Real.exp (2 * γ * t) * (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = Real.exp (2 * γ * t) *
              ∑ k ∈ Finset.range n, (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp (2 * γ * t) *
              ∑' k : ℕ, (Real.exp (C * t / ((k : ℝ) + 1)) - 1) ^ 2 :=
            mul_le_mul_of_nonneg_left
              ((summable_exp_perturbation_sq hC ht.1).sum_le_tsum (Finset.range n)
                fun _ _ ↦ sq_nonneg _)
              (Real.exp_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hint_le := setIntegral_mono_on hf_int hg_int measurableSet_Icc hpt
  have hg_val : (∫ t in Set.Icc 0 t₂, g t) =
      perturbationIntegral γ C t₂ * ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 := by
    dsimp [g]
    rw [integral_const_mul, ← perturbationIntegral_def, mul_comm]
  exact hint_le.trans_eq hg_val

end PerturbationIntegral

/-! ### Repaired asymptotic perturbation controllability -/

section RepairedProposition41

private lemma norm_sum_smul_expMomentVec_mono {t₂ t₂' : ℝ} (hle : t₂ ≤ t₂')
    (lam : ℕ → ℂ) (n : ℕ) (c : ℕ → ℂ) :
    ‖∑ k ∈ Finset.range n, c k • expMomentVec t₂ (lam k) 1‖ ^ 2 ≤
      ‖∑ k ∈ Finset.range n, c k • expMomentVec t₂' (lam k) 1‖ ^ 2 := by
  rw [lp_two_norm_sq_eq_integral_of_ae _ (coeFn_sum_smul_expMomentVec t₂ lam n c),
    lp_two_norm_sq_eq_integral_of_ae _ (coeFn_sum_smul_expMomentVec t₂' lam n c)]
  have hint : IntegrableOn
      (fun t : ℝ ↦ ‖∑ k ∈ Finset.range n, c k * Complex.exp (-lam k * (t : ℂ))‖ ^ 2)
      (Set.Icc 0 t₂') volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans hle⟩)

/-- **Repaired asymptotic perturbation controllability**: if the diagonal `ℓ²(ℕ, ℂ)` system with
eigenvalues `lam` in the strip `|Re(lam k)| ≤ γ` is exact null-controllable on `[0, t₁]` with
cutoff `t₂`, and `‖μ k - lam k‖ ≤ C / (k + 1)` (`C ≥ 0`), then `{expMomentVec t₂ (lam k) 1}`
satisfies a uniform Riesz–Fischer lower bound with some constant `α_sq > 0`, and for every
`t₂' ≥ t₂` satisfying `perturbationIntegral γ C t₂' < α_sq`, the perturbed system `μ` is exact
null-controllable on `[0, t₁']` with cutoff `t₂'` for every `t₁' ≥ t₂'`. -/
theorem repairedProposition4_1 {lam μ : ℕ → ℂ} {γ C t₁ t₂ : ℝ}
    (hctrl : IsDiagExactNullControllable lam t₁ t₂)
    (hγ : ∀ k : ℕ, |(lam k).re| ≤ γ)
    (hC : 0 ≤ C)
    (hμ : ∀ k : ℕ, ‖μ k - lam k‖ ≤ C / ((k : ℝ) + 1)) :
    ∃ α_sq : ℝ, 0 < α_sq ∧
      (∀ (n : ℕ) (c : ℕ → ℂ),
        α_sq * ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 ≤
          ‖∑ k ∈ Finset.range n, c k • expMomentVec t₂ (lam k) 1‖ ^ 2) ∧
      ∀ ⦃t₂' : ℝ⦄, t₂ ≤ t₂' → perturbationIntegral γ C t₂' < α_sq →
        ∀ ⦃t₁' : ℝ⦄, t₂' ≤ t₁' → IsDiagExactNullControllable μ t₁' t₂' := by
  obtain ⟨ht₂0, _, hsm_lam⟩ :=
    (isDiagExactNullControllable_iff_isStronglyMinimal lam t₁ t₂).mp hctrl
  obtain ⟨α_sq, hα_pos, hfin_lam⟩ :=
    InnerProductSpace.isStronglyMinimal_iff_exists_pos_fin_bound.mp hsm_lam
  have hrange_lam : ∀ (n : ℕ) (c : ℕ → ℂ),
      α_sq * ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 ≤
        ‖∑ k ∈ Finset.range n, c k • expMomentVec t₂ (lam k) 1‖ ^ 2 := fun n c ↦ by
    have hn := hfin_lam n (fun i : Fin n ↦ c i)
    rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range] at hn
    have hs1 : ∑ k ∈ Finset.range n, (if h : k < n then ‖c k‖ ^ 2 else 0) =
        ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    have hs2 : ∑ k ∈ Finset.range n,
        (if h : k < n then c k • expMomentVec t₂ (lam k) 1 else 0) =
        ∑ k ∈ Finset.range n, c k • expMomentVec t₂ (lam k) 1 :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    rwa [hs1, hs2] at hn
  refine ⟨α_sq, hα_pos, hrange_lam, fun {t₂'} ht₂_le hM_lt {t₁'} ht₁' ↦ ?_⟩
  have ht₂'0 : 0 ≤ t₂' := ht₂0.trans ht₂_le
  have hrange_lam' : ∀ (n : ℕ) (c : ℕ → ℂ),
      α_sq * ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 ≤
        ‖∑ k ∈ Finset.range n, c k • expMomentVec t₂' (lam k) 1‖ ^ 2 := fun n c ↦
    (hrange_lam n c).trans (norm_sum_smul_expMomentVec_mono ht₂_le lam n c)
  have hsm_lam' : InnerProductSpace.IsStronglyMinimal ℂ
      (fun k : ℕ ↦ expMomentVec t₂' (lam k) 1) := by
    refine InnerProductSpace.isStronglyMinimal_iff_exists_pos_fin_bound.mpr
      ⟨α_sq, hα_pos, fun n c ↦ ?_⟩
    let c' : ℕ → ℂ := fun k ↦ if hk : k < n then c ⟨k, hk⟩ else 0
    have hs1 : ∑ k ∈ Finset.range n, ‖c' k‖ ^ 2 = ∑ k : Fin n, ‖c k‖ ^ 2 := by
      rw [Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [c', Finset.mem_range.mp hk]
    have hs2 : ∑ k ∈ Finset.range n, c' k • expMomentVec t₂' (lam k) 1 =
        ∑ k : Fin n, c k • expMomentVec t₂' (lam k) 1 := by
      rw [Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [c', Finset.mem_range.mp hk]
    simpa only [hs1, hs2] using hrange_lam' n c'
  let q : ℝ := Real.sqrt (perturbationIntegral γ C t₂' / α_sq)
  have hM_nn : 0 ≤ perturbationIntegral γ C t₂' := perturbationIntegral_nonneg γ C t₂'
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    have hdiv_lt : perturbationIntegral γ C t₂' / α_sq < 1 := (div_lt_one hα_pos).mpr hM_lt
    calc q < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg hM_nn hα_pos.le) hdiv_lt
      _ = 1 := Real.sqrt_one
  have hq_sq : q ^ 2 = perturbationIntegral γ C t₂' / α_sq :=
    Real.sq_sqrt (div_nonneg hM_nn hα_pos.le)
  have hsm_μ : InnerProductSpace.IsStronglyMinimal ℂ
      (fun k : ℕ ↦ expMomentVec t₂' (μ k) 1) := by
    refine theorem4_1 hsm_lam' hq0 hq1 fun n c ↦ ?_
    have hsq : ‖∑ k ∈ Finset.range n,
          c k • (expMomentVec t₂' (μ k) 1 - expMomentVec t₂' (lam k) 1)‖ ^ 2 ≤
        (q * ‖∑ k ∈ Finset.range n, c k • expMomentVec t₂' (lam k) 1‖) ^ 2 := by
      calc ‖∑ k ∈ Finset.range n,
              c k • (expMomentVec t₂' (μ k) 1 - expMomentVec t₂' (lam k) 1)‖ ^ 2
          ≤ perturbationIntegral γ C t₂' * ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 :=
            perturbation_synthesis_bound ht₂'0 hγ hC hμ n c
        _ = (perturbationIntegral γ C t₂' / α_sq) *
              (α_sq * ∑ k ∈ Finset.range n, ‖c k‖ ^ 2) := by
            field_simp [hα_pos.ne']
        _ ≤ q ^ 2 * ‖∑ k ∈ Finset.range n, c k • expMomentVec t₂' (lam k) 1‖ ^ 2 := by
            rw [hq_sq]
            exact mul_le_mul_of_nonneg_left (hrange_lam' n c) (div_nonneg hM_nn hα_pos.le)
        _ = (q * ‖∑ k ∈ Finset.range n, c k • expMomentVec t₂' (lam k) 1‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact (isDiagExactNullControllable_iff_isStronglyMinimal μ t₁' t₂').mpr ⟨ht₂'0, ht₁', hsm_μ⟩

/-- Small-perturbation unconditional corollary of `repairedProposition4_1`: if the diagonal
system `lam` with `|Re(lam k)| ≤ γ` is exact null-controllable on `[0, t₁]` with cutoff `t₂`,
then there exists a threshold `C₀ > 0` such that every perturbed sequence `μ` satisfying
`‖μ k - lam k‖ ≤ C / (k + 1)` with `0 ≤ C < C₀` is exact null-controllable on `[0, t₁']` with
the same cutoff `t₂` for all `t₁' ≥ t₂`. -/
theorem repairedProposition4_1_exists_perturbation_bound {lam : ℕ → ℂ} {γ t₁ t₂ : ℝ}
    (hctrl : IsDiagExactNullControllable lam t₁ t₂) (hγ : ∀ k : ℕ, |(lam k).re| ≤ γ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {C : ℝ} {μ : ℕ → ℂ}, 0 ≤ C → C < C₀ →
      (∀ k : ℕ, ‖μ k - lam k‖ ≤ C / ((k : ℝ) + 1)) →
      ∀ ⦃t₁' : ℝ⦄, t₂ ≤ t₁' → IsDiagExactNullControllable μ t₁' t₂ := by
  obtain ⟨α_sq, hα_pos, hrange_α, _⟩ :=
    repairedProposition4_1 hctrl hγ le_rfl (μ := lam) (fun k ↦ by simp)
  obtain ⟨ht₂0, _, hsm_lam⟩ :=
    (isDiagExactNullControllable_iff_isStronglyMinimal lam t₁ t₂).mp hctrl
  let S₀ : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  let g : ℝ → ℝ := fun C ↦
    t₂ * Real.exp (2 * max γ 0 * t₂) * ((Real.exp (C * t₂) * (C * t₂)) ^ 2 * S₀)
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0)) α_sq hα_pos
  refine ⟨C₀, hC₀_pos, fun {C} {μ} hC0 hCC₀ hμ {t₁'} ht₁' ↦ ?_⟩
  have hdist : dist C 0 < C₀ := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hC0]
  have hg_lt : g C < α_sq := by
    have hd := hC₀ hdist
    rw [hg0, Real.dist_eq, sub_zero] at hd
    exact (le_abs_self (g C)).trans_lt hd
  have hM_lt : perturbationIntegral γ C t₂ < α_sq :=
    (perturbationIntegral_le_cubic_bound γ hC0 ht₂0 le_rfl).trans_lt hg_lt
  let q : ℝ := Real.sqrt (perturbationIntegral γ C t₂ / α_sq)
  have hM_nn : 0 ≤ perturbationIntegral γ C t₂ := perturbationIntegral_nonneg γ C t₂
  have hq1 : q < 1 := by
    simpa using Real.sqrt_lt_sqrt (div_nonneg hM_nn hα_pos.le) ((div_lt_one hα_pos).mpr hM_lt)
  have hsm_μ : InnerProductSpace.IsStronglyMinimal ℂ (fun k : ℕ ↦ expMomentVec t₂ (μ k) 1) := by
    refine theorem4_1 hsm_lam (Real.sqrt_nonneg _) hq1 fun n c ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    calc ‖∑ k ∈ Finset.range n, c k • (expMomentVec t₂ (μ k) 1 - expMomentVec t₂ (lam k) 1)‖ ^ 2
        ≤ perturbationIntegral γ C t₂ * ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 :=
          perturbation_synthesis_bound ht₂0 hγ hC0 hμ n c
      _ = (perturbationIntegral γ C t₂ / α_sq) * (α_sq * ∑ k ∈ Finset.range n, ‖c k‖ ^ 2) := by
          field_simp [hα_pos.ne']
      _ ≤ q ^ 2 * ‖∑ k ∈ Finset.range n, c k • expMomentVec t₂ (lam k) 1‖ ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg hM_nn hα_pos.le)]
          exact mul_le_mul_of_nonneg_left (hrange_α n c) (div_nonneg hM_nn hα_pos.le)
      _ = (q * ‖∑ k ∈ Finset.range n, c k • expMomentVec t₂ (lam k) 1‖) ^ 2 := by ring
  exact (isDiagExactNullControllable_iff_isStronglyMinimal μ t₁' t₂).mpr ⟨ht₂0, ht₁', hsm_μ⟩

end RepairedProposition41

/-! ### Counterexample to unconditional $O(1/k)$ perturbation at fixed cutoff -/

section CounterexampleProp41

private noncomputable def lamEx (k : ℕ) : ℂ :=
  2 * (π : ℂ) * Complex.I * (k : ℂ)

private noncomputable def muEx : ℕ → ℂ
  | 0 => 2 * (π : ℂ) * Complex.I
  | k + 1 => lamEx (k + 1)

private lemma inner_expMomentVec_lamEx (j k : ℕ) :
    ⟪expMomentVec 1 (lamEx j) 1, expMomentVec 1 (lamEx k) 1⟫_ℂ =
      if j = k then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun τ : ℝ ↦
        ⟪(expMomentVec 1 (lamEx j) 1 : ℝ → ℂ) τ,
          (expMomentVec 1 (lamEx k) 1 : ℝ → ℂ) τ⟫_ℂ)
      =ᵐ[volume.restrict (Set.Icc 0 1)]
      fun τ : ℝ ↦ Complex.exp (2 * (π : ℂ) * Complex.I * ((j : ℂ) - (k : ℂ)) * (τ : ℂ)) := by
    filter_upwards [coeFn_expMomentVec 1 (lamEx j) 1, coeFn_expMomentVec 1 (lamEx k) 1]
      with τ hj hk
    rw [hj, hk, mul_one, mul_one, RCLike.inner_apply, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-lamEx j * (τ : ℂ)) = lamEx j * (τ : ℂ) := by
      simp [lamEx, map_ofNat]
    rw [hconj, ← Complex.exp_add]
    congr 1
    dsimp [lamEx]
    ring
  rw [integral_congr_ae hae]
  by_cases hjk : j = k
  · subst hjk
    simp [sub_self, Real.volume_real_Icc_of_le zero_le_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, ← restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le zero_le_one]
    let m : ℤ := (j : ℤ) - (k : ℤ)
    have hm_ne : (m : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (Nat.cast_injective.ne hjk)
    let ω : ℂ := 2 * (π : ℂ) * Complex.I * (m : ℂ)
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hω_ne : ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hm_ne
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (ω * (x : ℂ)) / ω)
          (Complex.exp (ω * (τ : ℂ))) τ := by
      intro τ _
      have hd1 : HasDerivAt (fun x : ℝ ↦ ω * (x : ℂ)) ω τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul ω
      have hd2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (ω * (x : ℂ)))
          (Complex.exp (ω * (τ : ℂ)) * ω) τ :=
        (Complex.hasDerivAt_exp _).comp τ hd1
      exact (hd2.div_const ω).congr_deriv (mul_div_cancel_right₀ _ hω_ne)
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (ω * (x : ℂ))) volume 0 1 :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hcongr : (∫ τ in (0 : ℝ)..1,
        Complex.exp (2 * (π : ℂ) * Complex.I * ((j : ℂ) - (k : ℂ)) * (τ : ℂ))) =
        ∫ τ in (0 : ℝ)..1, Complex.exp (ω * (τ : ℂ)) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      congr 2
      dsimp [ω, m]
      push_cast
      ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp ω = 1 := by
      have hω1 : ω = (m : ℂ) * (2 * (π : ℂ) * Complex.I) := by
        dsimp [ω]; ring
      rw [hω1, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [Complex.ofReal_one, mul_one, hexp1, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self]

/-- **Counterexample for fixed cutoff `t₂` (and arbitrarily large `t₁ → ∞`)**: there exist
purely imaginary harmonic frequencies `lam_ex` (`lam_ex k = 2π i k`) and an `O(1/k)` perturbation
`μ_ex` (`‖μ_ex k - lam_ex k‖ ≤ 2π / (k + 1)`) such that `{expMomentVec 1 (lam_ex k) 1}_{k ∈ ℕ}` is
orthonormal in `L²([0, 1], ℂ)` — hence `lam_ex` is exact null-controllable on `[0, t₁]` with
cutoff `t₂ = 1` for every `t₁ ≥ 1` — while `μ_ex 0 = μ_ex 1` forces
`expMomentVec t₂ (μ_ex 0) 1 = expMomentVec t₂ (μ_ex 1) 1` and destroys exact null-controllability
for all `(t₁', t₂)`. -/
theorem counterexample_prop4_1_fixed_cutoff :
    ∃ lam_ex μ_ex : ℕ → ℂ,
      (∀ k : ℕ, |(lam_ex k).re| ≤ 0) ∧
      (∀ k : ℕ, ‖μ_ex k - lam_ex k‖ ≤ (2 * π) / ((k : ℝ) + 1)) ∧
      (∀ j k : ℕ,
        ⟪expMomentVec 1 (lam_ex j) 1, expMomentVec 1 (lam_ex k) 1⟫_ℂ =
          if j = k then 1 else 0) ∧
      Orthonormal ℂ (fun k : ℕ ↦ expMomentVec 1 (lam_ex k) 1) ∧
      (∀ t₁ : ℝ, 1 ≤ t₁ → IsDiagExactNullControllable lam_ex t₁ 1) ∧
      (∀ t₂ : ℝ, expMomentVec t₂ (μ_ex 0) 1 = expMomentVec t₂ (μ_ex 1) 1) ∧
      (∀ t₁' t₂ : ℝ, ¬ IsDiagExactNullControllable μ_ex t₁' t₂) := by
  have horth : Orthonormal ℂ (fun k : ℕ ↦ expMomentVec 1 (lamEx k) 1) :=
    orthonormal_iff_ite.mpr inner_expMomentVec_lamEx
  have hmu01 : muEx 0 = muEx 1 := by simp [muEx, lamEx]
  refine ⟨lamEx, muEx, ?_, ?_, inner_expMomentVec_lamEx, horth, ?_, ?_, ?_⟩
  · intro k
    simp [lamEx]
  · intro k
    cases k with
    | zero =>
      simp only [muEx, lamEx, Nat.cast_zero, mul_zero, sub_zero, zero_add, div_one,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, le_rfl]
    | succ k =>
      simp only [muEx, sub_self, norm_zero]
      positivity
  · intro t₁ ht₁
    exact (isDiagExactNullControllable_iff_isStronglyMinimal lamEx t₁ 1).mpr
      ⟨zero_le_one, ht₁, horth.isStronglyMinimal⟩
  · intro t₂
    rw [hmu01]
  · intro t₁' t₂ hctrl
    obtain ⟨_, _, hmom⟩ := (isDiagExactNullControllable_iff_moment muEx t₁' t₂).mp hctrl
    obtain ⟨uLp, huLp⟩ := hmom (lp.single 2 0 (1 : ℂ))
    have h0 := huLp 0
    have h1 := huLp 1
    rw [hmu01] at h0
    have heq : ((lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) : lp _ 2) : ℕ → ℂ) 0 =
        ((lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) : lp _ 2) : ℕ → ℂ) 1 :=
      h0.trans h1.symm
    simp at heq

end CounterexampleProp41

/-! ### Joint parabolic $\ell^2$ controllability and unbounded-input extrapolation witness -/

section ParabolicWitness

/-- Concrete parabolic diagonal eigenvalues `λ_n = -((n + 1) π)²` on `ℓ²(ℕ, ℂ)` corresponding to
the Dirichlet heat modes on `[0, 1]`. -/
noncomputable def parabolicDiagEigenvalue (n : ℕ) : ℂ :=
  -((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ)

/-- Definitional unfolding of `parabolicDiagEigenvalue`. -/
theorem parabolicDiagEigenvalue_def :
    parabolicDiagEigenvalue = fun n : ℕ ↦ -((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) := rfl

/-- Pointwise evaluation of `parabolicDiagEigenvalue`. -/
@[simp, grind =]
theorem parabolicDiagEigenvalue_apply (n : ℕ) :
    parabolicDiagEigenvalue n = -((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) := rfl

/-- Every parabolic eigenvalue `parabolicDiagEigenvalue n` has nonpositive real part. -/
theorem parabolicDiagEigenvalue_re_nonpos (n : ℕ) :
    (parabolicDiagEigenvalue n).re ≤ 0 := by
  have h : parabolicDiagEigenvalue n = ((-((((n + 1 : ℕ) : ℝ) * π) ^ 2) : ℝ) : ℂ) := by
    rw [parabolicDiagEigenvalue_apply]
    push_cast
    ring
  rw [h, Complex.ofReal_re]
  linarith [sq_nonneg (((n + 1 : ℕ) : ℝ) * π)]

/-- The diagonal Dirichlet heat system `x_k'(t) = -((k + 1) π)² x_k(t) + u(t)` on `ℓ²(ℕ, ℂ)` is
exact null-controllable on `[0, t₁]` by `L²` controls vanishing after `t₂` for every
`0 < t₂ ≤ t₁`. -/
theorem isDiagExactNullControllable_parabolicDiagEigenvalue {t₁ t₂ : ℝ}
    (ht₂ : 0 < t₂) (ht₁ : t₂ ≤ t₁) :
    IsDiagExactNullControllable parabolicDiagEigenvalue t₁ t₂ :=
  (isDiagExactNullControllable_iff_isStronglyMinimal parabolicDiagEigenvalue t₁ t₂).mpr
    ⟨ht₂.le, ht₁, isStronglyMinimal_expMomentVec_heat ht₂⟩

private lemma extrapolationShift_sub_parabolicDiagEigenvalue_ne_zero (k : ℕ) :
    (((diagLpSemigroup parabolicDiagEigenvalue
        parabolicDiagEigenvalue_re_nonpos).extrapolationShift : ℝ) : ℂ) -
      parabolicDiagEigenvalue k ≠ 0 := by
  intro hsub
  let S := diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos
  let hS :=
    isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos
  have heq : ((S.extrapolationShift : ℝ) : ℂ) = parabolicDiagEigenvalue k := sub_eq_zero.mp hsub
  let hbdd : ∃ γ : ℝ, ∀ n : ℕ, (parabolicDiagEigenvalue n).re ≤ γ :=
    ⟨0, parabolicDiagEigenvalue_re_nonpos⟩
  let ek : (S.complexGenerator hS).domain :=
    ⟨lp.single 2 k 1,
      single_mem_complexGenerator_ofLpComplexMultiplication
        (p := 2) ENNReal.ofNat_ne_top parabolicDiagEigenvalue hbdd k 1⟩
  have hek_eig : S.complexGenerator hS ek =
      ((S.extrapolationShift : ℝ) : ℂ) • (ek : lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [heq]
    exact ofLpComplexMultiplication_complexGenerator_single
      (p := 2) ENNReal.ofNat_ne_top parabolicDiagEigenvalue hbdd k
  have hek0 := LinearPMap.eq_zero_of_apply_eq_smul
    (S.extrapolationShift_mem_resolventSet_complexGenerator hS) ek hek_eig
  have hk0 := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ u k) (congrArg Subtype.val hek0)
  simp [ek] at hk0

/-- Square-summability of `(((extrapolationShift : ℝ) : ℂ) - parabolicDiagEigenvalue k)⁻¹`. -/
theorem parabolicResolventUnit_memℓp :
    Memℓp (fun k : ℕ ↦
      ((((diagLpSemigroup parabolicDiagEigenvalue
          parabolicDiagEigenvalue_re_nonpos).extrapolationShift : ℝ) : ℂ) -
        parabolicDiagEigenvalue k)⁻¹) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  let lam0 : ℝ :=
    (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos).extrapolationShift
  obtain ⟨N, hN⟩ := exists_nat_gt (|lam0| + 1)
  refine (summable_nat_add_iff N).mp ?_
  have hdom : Summable (fun m : ℕ ↦ 1 / (((m + N : ℕ) : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff N).mpr summable_inv_nat_add_one_sq).congr fun m ↦ by push_cast; rfl
  refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  let k : ℕ := m + N
  have hk_ge : |lam0| + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
    have hmN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_add_left N m
    push_cast; linarith [hN.le]
  have hpi2 : (4 : ℝ) ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
  have hreal_ge : ((k : ℝ) + 1) ≤ lam0 + (((k + 1 : ℕ) : ℝ) * π) ^ 2 := by
    have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 * 4 ≤ (((k + 1 : ℕ) : ℝ) * π) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hpi2 (sq_nonneg _)
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hlin : |lam0| + ((k : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * 4 := by
      have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hk_cast] at hk_ge h1 ⊢; nlinarith
    linarith [neg_abs_le lam0]
  have hval : ((lam0 : ℂ) - parabolicDiagEigenvalue k) =
      ((lam0 + (((k + 1 : ℕ) : ℝ) * π) ^ 2 : ℝ) : ℂ) := by
    rw [parabolicDiagEigenvalue_apply]; push_cast; ring
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnorm_inv : ‖(((lam0 : ℂ) - parabolicDiagEigenvalue k))⁻¹‖ ≤ 1 / ((k : ℝ) + 1) := by
    rw [norm_inv, hval, Complex.norm_real,
      Real.norm_of_nonneg (hk1_pos.le.trans hreal_ge), one_div]
    exact inv_anti₀ hk1_pos hreal_ge
  rw [ENNReal.toReal_ofNat, Real.rpow_two]
  simpa only [one_div, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm_inv 2

/-- Resolvent-image vector `((λ₀ - λ_k)⁻¹)_{k ∈ ℕ}` in `ℓ²(ℕ, ℂ)` realizing the unit-weight
extrapolated input `(1, 1, …)`. -/
noncomputable def parabolicResolventUnitVec : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k : ℕ ↦
    ((((diagLpSemigroup parabolicDiagEigenvalue
        parabolicDiagEigenvalue_re_nonpos).extrapolationShift : ℝ) : ℂ) -
      parabolicDiagEigenvalue k)⁻¹,
    parabolicResolventUnit_memℓp⟩

private lemma parabolicResolventUnitVec_notMem_domain :
    parabolicResolventUnitVec ∉
      ((diagLpSemigroup parabolicDiagEigenvalue
          parabolicDiagEigenvalue_re_nonpos).complexGenerator
        (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue
          parabolicDiagEigenvalue_re_nonpos)).domain := by
  change parabolicResolventUnitVec ∉
    ((ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top
        parabolicDiagEigenvalue ⟨0, parabolicDiagEigenvalue_re_nonpos⟩).complexGenerator
      (isComplexLinear_ofLpComplexMultiplication (p := 2) ENNReal.ofNat_ne_top
        parabolicDiagEigenvalue ⟨0, parabolicDiagEigenvalue_re_nonpos⟩)).domain
  rw [ofLpComplexMultiplication_mem_complexDomain_iff,
    memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  intro hsum
  let lam0 : ℝ :=
    (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos).extrapolationShift
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |lam0|)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (1 / 4) (by norm_num)
  let k : ℕ := max N M
  have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left N M
  have hdist := hM k (le_max_right N M)
  rw [Real.dist_eq, sub_zero, ENNReal.toReal_ofNat, Real.rpow_two,
    abs_of_nonneg (sq_nonneg _)] at hdist
  have hpi2 : (4 : ℝ) ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
  have hnum_ge : 2 * |lam0| ≤ (((k + 1 : ℕ) : ℝ) * π) ^ 2 := by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hsq : (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (((k + 1 : ℕ) : ℝ) * π) ^ 2 := by
      rw [mul_pow]; nlinarith
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    linarith [hN.le]
  have hden_pos : 0 < lam0 + (((k + 1 : ℕ) : ℝ) * π) ^ 2 := by
    linarith [neg_abs_le lam0, show (0 : ℝ) < (((k + 1 : ℕ) : ℝ) * π) ^ 2 by positivity]
  have hval : ‖parabolicDiagEigenvalue k * parabolicResolventUnitVec k‖ =
      (((k + 1 : ℕ) : ℝ) * π) ^ 2 / (lam0 + (((k + 1 : ℕ) : ℝ) * π) ^ 2) := by
    change ‖parabolicDiagEigenvalue k * (((lam0 : ℂ) - parabolicDiagEigenvalue k))⁻¹‖ = _
    have hdenC : ((lam0 : ℂ) - parabolicDiagEigenvalue k) =
        ((lam0 + (((k + 1 : ℕ) : ℝ) * π) ^ 2 : ℝ) : ℂ) := by
      rw [parabolicDiagEigenvalue_apply]; push_cast; ring
    have hnumC : ((((k + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) =
        (((((k + 1 : ℕ) : ℝ) * π) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, norm_inv, hdenC, parabolicDiagEigenvalue_apply, norm_neg, hnumC,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hden_pos.le, div_eq_mul_inv]
  have hhalf : (1 / 2 : ℝ) ≤ ‖parabolicDiagEigenvalue k * parabolicResolventUnitVec k‖ := by
    rw [hval, le_div_iff₀ hden_pos]; linarith [le_abs_self lam0]
  nlinarith

/-- Singular unit-weight control element `(1, 1, …)` in the complex extrapolation space of the
Dirichlet heat diagonal semigroup on `ℓ²(ℕ, ℂ)`, defined via the inverse canonical resolvent
isometry applied to `parabolicResolventUnitVec`. -/
noncomputable def parabolicUnitInput :
    ComplexExtrapolationSpace
      (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos) :=
  (ComplexExtrapolationSpace.canonicalResolventLiComplex
    (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
    (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue
      parabolicDiagEigenvalue_re_nonpos)).symm parabolicResolventUnitVec

/-- Definitional unfolding of `parabolicUnitInput`. -/
theorem parabolicUnitInput_def :
    parabolicUnitInput =
      (ComplexExtrapolationSpace.canonicalResolventLiComplex
        (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
        (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue
          parabolicDiagEigenvalue_re_nonpos)).symm parabolicResolventUnitVec := rfl

/-- `parabolicUnitInput` is genuinely unbounded: it lies outside `Set.range embedCLM`. -/
theorem parabolicUnitInput_notMem_range_embedCLM :
    parabolicUnitInput ∉
      Set.range
        (ComplexExtrapolationSpace.embedCLM
          (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
          (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue
            parabolicDiagEigenvalue_re_nonpos)) := by
  rintro ⟨x, hx⟩
  apply parabolicResolventUnitVec_notMem_domain
  have hR : ComplexExtrapolationSpace.canonicalResolventLiComplex
      (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      parabolicUnitInput = parabolicResolventUnitVec :=
    LinearIsometryEquiv.apply_symm_apply _ _
  rw [← hR, ← hx, ComplexExtrapolationSpace.canonicalResolventLiComplex_apply_embedCLM]
  exact LinearPMap.resolvent_mem_domain
    ((diagLpSemigroup parabolicDiagEigenvalue
      parabolicDiagEigenvalue_re_nonpos).extrapolationShift_mem_resolventSet_complexGenerator _) x

/-- Every standard basis eigenvector pairs with `parabolicUnitInput` with unit weight `1`. -/
@[simp]
theorem extrapDualPairing_parabolicUnitInput (k : ℕ) :
    ComplexExtrapolationSpace.extrapDualPairing
      (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      (diagAdjointEigenvector parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos k)
      parabolicUnitInput = 1 := by
  rw [ComplexExtrapolationSpace.extrapDualPairing_apply,
    complexAdjointGenerator_diagAdjointEigenvector, coe_diagAdjointEigenvector]
  have hR : ComplexExtrapolationSpace.canonicalResolventLiComplex
      (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      parabolicUnitInput = parabolicResolventUnitVec :=
    LinearIsometryEquiv.apply_symm_apply _ _
  rw [hR, ← sub_smul, inner_smul_left, map_sub, RCLike.star_def, RCLike.conj_conj,
    RCLike.conj_conj, lp.inner_single_left]
  simp only [RCLike.inner_apply, map_one, mul_one]
  exact mul_inv_cancel₀ (extrapolationShift_sub_parabolicDiagEigenvalue_ne_zero k)

private lemma inner_lpSingle_eq_ite (j k : ℕ) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ),
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)⟫_ℂ = if j = k then 1 else 0 := by
  rw [lp.inner_single_left]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) hjk]; simp [hjk]

/-- The standard unit basis `{lp.single 2 k 1}_{k ∈ ℕ}` is a `(1, 1)`-Riesz basis of
`ℓ²(ℕ, ℂ)`. -/
theorem isRieszBasis_lpSingle :
    InnerProductSpace.IsRieszBasis ℂ
      (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) 1 1 := by
  have horth : Orthonormal ℂ (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) :=
    orthonormal_iff_ite.mpr inner_lpSingle_eq_ite
  have hbot : (Submodule.span ℂ
      (Set.range fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx; ext k
    have hk := (Submodule.mem_orthogonal _ x).mp hx
      (lp.single 2 k 1) (Submodule.subset_span ⟨k, rfl⟩)
    rw [lp.inner_single_left] at hk; simpa using hk
  let hb : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := HilbertBasis.mkOfOrthogonalEqBot horth hbot
  have hrb := hb.isRieszBasis
  rwa [HilbertBasis.coe_mkOfOrthogonalEqBot] at hrb

private lemma parabolicDuhamelSeq_memℓp {u : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hu_t : MemLp u 2 (volume.restrict (Set.Ioc 0 t))) :
    Memℓp (fun k : ℕ ↦
      ∫ τ in Set.Ioc 0 t, Complex.exp (parabolicDiagEigenvalue k * ((t - τ : ℝ) : ℂ)) * u τ) 2 := by
  let μt : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  let U2 : ℝ := ∫ τ in Set.Ioc 0 t, ‖u τ‖ ^ 2
  have hU2_nn : 0 ≤ U2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hdom : Summable (fun k : ℕ ↦ (U2 / (2 * π ^ 2)) * (1 / ((k : ℝ) + 1) ^ 2)) :=
    summable_inv_nat_add_one_sq.mul_left _
  refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  let ek : ℝ → ℝ := fun τ ↦ ‖Complex.exp (parabolicDiagEigenvalue k * ((t - τ : ℝ) : ℂ))‖
  have hek_cont : Continuous ek := by dsimp [ek]; fun_prop
  have hek_mem : MemLp ek (ENNReal.ofReal 2) μt := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq_norm hek_cont.aestronglyMeasurable]
    exact ((hek_cont.norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hu_norm_mem : MemLp (fun τ : ℝ ↦ ‖u τ‖) (ENNReal.ofReal 2) μt := by
    rw [ENNReal.ofReal_ofNat]; exact hu_t.norm
  have hprod_int : Integrable (fun τ : ℝ ↦ ek τ * ‖u τ‖) μt := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hek_cont.continuousOn
    have hbnd : ∀ᵐ τ ∂μt, ‖ek τ‖ ≤ M :=
      (ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun τ hτ ↦ hM τ ⟨hτ.1.le, hτ.2⟩)
    exact (hu_t.norm.integrable one_le_two).bdd_mul hek_cont.aestronglyMeasurable hbnd
  have hnorm_le_int :
      ‖∫ τ in Set.Ioc 0 t, Complex.exp (parabolicDiagEigenvalue k * ((t - τ : ℝ) : ℂ)) * u τ‖ ≤
        ∫ τ, ek τ * ‖u τ‖ ∂μt :=
    norm_integral_le_of_norm_le hprod_int (Eventually.of_forall fun τ ↦ by rw [norm_mul])
  have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hek_mem hu_norm_mem
  let ω : ℝ := (((k + 1 : ℕ) : ℝ) * π) ^ 2
  have hω_pos : 0 < ω := by positivity
  have hek_sq_le : (∫ τ, ‖ek τ‖ ^ 2 ∂μt) ≤ 1 / (2 * ω) := by
    have hae_eq : (fun τ : ℝ ↦ ‖ek τ‖ ^ 2) =ᵐ[μt]
        fun τ : ℝ ↦ Real.exp (-2 * ω * (t - τ)) := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun τ _ ↦ ?_)
      change ‖‖Complex.exp (parabolicDiagEigenvalue k * ((t - τ : ℝ) : ℂ))‖‖ ^ 2 =
        Real.exp (-2 * ω * (t - τ))
      rw [norm_norm, Complex.norm_exp, ← Real.exp_nat_mul _ 2]
      have hc : parabolicDiagEigenvalue k * ((t - τ : ℝ) : ℂ) = ((-ω * (t - τ) : ℝ) : ℂ) := by
        rw [parabolicDiagEigenvalue_apply]; push_cast [ω]; ring
      rw [hc, Complex.ofReal_re]; congr 1; ring
    rw [integral_congr_ae hae_eq]; dsimp [μt]; rw [← intervalIntegral.integral_of_le ht]
    let F : ℝ → ℝ := fun τ ↦ Real.exp (-2 * ω * (t - τ)) / (2 * ω)
    have hderiv : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt F (Real.exp (-2 * ω * (t - τ))) τ := fun τ _ ↦ by
      have hd_lin : HasDerivAt (fun x : ℝ ↦ -2 * ω * (t - x)) (2 * ω) τ := by
        simpa [mul_neg_one, neg_neg] using
          ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).const_mul (-2 * ω)
      exact (((Real.hasDerivAt_exp _).comp τ hd_lin).div_const (2 * ω)).congr_deriv
        (mul_div_cancel_right₀ _ (by positivity))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    dsimp [F]; rw [sub_self, mul_zero, Real.exp_zero, sub_zero]
    linarith [show 0 ≤ Real.exp (-2 * ω * t) / (2 * ω) by positivity]
  have heLp_ek : (∫ τ, ‖ek τ‖ ^ (2 : ℝ) ∂μt) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ τ, ‖ek τ‖ ^ 2 ∂μt) := by
    have hcongr : (fun τ : ℝ ↦ ‖ek τ‖ ^ (2 : ℝ)) = fun τ : ℝ ↦ ‖ek τ‖ ^ 2 := by
      ext τ; exact Real.rpow_two ‖ek τ‖
    rw [hcongr, Real.sqrt_eq_rpow]
  have heLp_u : (∫ τ, ‖‖u τ‖‖ ^ (2 : ℝ) ∂μt) ^ (1 / (2 : ℝ)) = Real.sqrt U2 := by
    have hcongr : (fun τ : ℝ ↦ ‖‖u τ‖‖ ^ (2 : ℝ)) = fun τ : ℝ ↦ ‖u τ‖ ^ 2 := by
      ext τ; rw [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two]
    rw [hcongr, Real.sqrt_eq_rpow]
  have hprod_bound : (∫ τ, ‖ek τ‖ * ‖‖u τ‖‖ ∂μt) ≤
      Real.sqrt (∫ τ, ‖ek τ‖ ^ 2 ∂μt) * Real.sqrt U2 := by
    simpa only [heLp_ek, heLp_u] using hholder
  have hnorm_ek_eq : (∫ τ, ek τ * ‖u τ‖ ∂μt) = ∫ τ, ‖ek τ‖ * ‖‖u τ‖‖ ∂μt := by
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    change ek τ * ‖u τ‖ = ‖ek τ‖ * ‖‖u τ‖‖
    have hek_nn : 0 ≤ ek τ := norm_nonneg _
    rw [Real.norm_of_nonneg hek_nn, Real.norm_of_nonneg (norm_nonneg _)]
  have hle_sqrt :
      ‖∫ τ in Set.Ioc 0 t, Complex.exp (parabolicDiagEigenvalue k * ((t - τ : ℝ) : ℂ)) * u τ‖ ≤
        Real.sqrt (1 / (2 * ω)) * Real.sqrt U2 :=
    (hnorm_le_int.trans_eq hnorm_ek_eq).trans <| hprod_bound.trans <|
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hek_sq_le) (Real.sqrt_nonneg _)
  rw [ENNReal.toReal_ofNat, Real.rpow_two]
  calc ‖∫ τ in Set.Ioc 0 t, Complex.exp (parabolicDiagEigenvalue k * ((t - τ : ℝ) : ℂ)) * u τ‖ ^ 2
      ≤ (Real.sqrt (1 / (2 * ω)) * Real.sqrt U2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 2
    _ = (1 / (2 * ω)) * U2 := by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hU2_nn]
    _ = U2 / (2 * π ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        dsimp [ω]
        rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl]
        field_simp [hk_pos.ne', hpi_ne]

/-- **Unbounded-control admissibility on `ℓ²(ℕ, ℂ)`**: the single-input operator
`oneInputOperator _ _ parabolicUnitInput` (with `parabolicUnitInput ∉ range embedCLM`) satisfies
`IsAdmissibleControl` for the parabolic diagonal semigroup `λ_k = -((k + 1) π)²`. -/
theorem isAdmissibleControl_parabolicUnitInput :
    IsAdmissibleControl
      (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      (oneInputOperator
        (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
        (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
        parabolicUnitInput) := by
  refine isAdmissibleControl_iff.mpr fun u t ht hu ↦ ?_
  have hu_t : MemLp u 2 (volume.restrict (Set.Ioc 0 t)) := hu t ht
  let S := diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos
  let hS :=
    isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos
  let ySeq : ℕ → ℂ := fun k ↦
    ∫ τ in Set.Ioc 0 t, Complex.exp (parabolicDiagEigenvalue k * ((t - τ : ℝ) : ℂ)) * u τ
  let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨ySeq, parabolicDuhamelSeq_memℓp ht hu_t⟩
  refine ⟨y, ?_⟩
  let lhs := ∫ τ in Set.Ioc 0 t,
    (ComplexExtrapolationSpace.extSemigroup S hS).realOperator (t - τ)
      (oneInputOperator S hS parabolicUnitInput (u τ))
  have hlhs_eq : lhs =
      extrapMildSolution S hS (oneInputOperator S hS parabolicUnitInput) 0 u t := by
    rw [extrapMildSolution_eq_embedCLM_add_integral, map_zero, map_zero, zero_add]
  apply (ComplexExtrapolationSpace.canonicalResolventLiComplex S hS).injective
  ext k
  have hpair_eq :
      ComplexExtrapolationSpace.extrapDualPairing S hS
        (diagAdjointEigenvector parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos k)
        (ComplexExtrapolationSpace.embedCLM S hS y) =
      ComplexExtrapolationSpace.extrapDualPairing S hS
        (diagAdjointEigenvector parabolicDiagEigenvalue
          parabolicDiagEigenvalue_re_nonpos k) lhs := by
    have hyk : ⟪(diagAdjointEigenvector parabolicDiagEigenvalue
          parabolicDiagEigenvalue_re_nonpos k : lp (fun _ : ℕ ↦ ℂ) 2), y⟫_ℂ = ySeq k := by
      rw [coe_diagAdjointEigenvector, lp.inner_single_left]
      simp [y]
    rw [ComplexExtrapolationSpace.extrapDualPairing_embedCLM, hyk, hlhs_eq,
      extrapDualPairing_extrapMildSolution_eq S hS parabolicUnitInput
        (complexAdjointGenerator_diagAdjointEigenvector
          parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos k) 0 ht hu_t,
      inner_zero_right, zero_add]
    dsimp [ySeq]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    have hp := extrapDualPairing_parabolicUnitInput k
    change Complex.exp (parabolicDiagEigenvalue k * ((t - τ : ℝ) : ℂ)) * u τ =
      Complex.exp (parabolicDiagEigenvalue k * (t : ℂ)) *
        (Complex.exp (-parabolicDiagEigenvalue k * (τ : ℂ)) *
          ComplexExtrapolationSpace.extrapDualPairing
            (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
            (isComplexLinear_diagLpSemigroup
              parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
            (diagAdjointEigenvector parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos k)
            parabolicUnitInput * u τ)
    rw [hp, mul_one, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hpair_coord : ∀ z : ComplexExtrapolationSpace S hS,
      ComplexExtrapolationSpace.extrapDualPairing S hS
        (diagAdjointEigenvector parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos k) z =
      (((S.extrapolationShift : ℝ) : ℂ) - parabolicDiagEigenvalue k) *
        (ComplexExtrapolationSpace.canonicalResolventLiComplex S hS z : ℕ → ℂ) k := fun z ↦ by
    rw [ComplexExtrapolationSpace.extrapDualPairing_apply,
      complexAdjointGenerator_diagAdjointEigenvector, coe_diagAdjointEigenvector,
      ← sub_smul, inner_smul_left, map_sub, RCLike.star_def, RCLike.conj_conj,
      RCLike.conj_conj, lp.inner_single_left]
    simp
  rw [hpair_coord, hpair_coord] at hpair_eq
  exact mul_left_cancel₀ (extrapolationShift_sub_parabolicDiagEigenvalue_ne_zero k) hpair_eq

/-- **Concrete instantiation of `theorem3_3_zero` for an unbounded control operator**: the
extrapolated Dirichlet heat system on `ℓ²(ℕ, ℂ)` with singular unit-weight input
`parabolicUnitInput ∉ range embedCLM` satisfies `IsExactNullControllable` on `[0, t₁]` by `L²`
controls vanishing after `t₂` for every `0 < t₂ ≤ t₁`. -/
theorem isExactNullControllable_parabolicUnitInput {t₁ t₂ : ℝ}
    (ht₂ : 0 < t₂) (ht₁ : t₂ ≤ t₁) :
    IsExactNullControllable
      (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      (oneInputOperator
        (diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
        (isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
        parabolicUnitInput) t₁ t₂ := by
  let S := diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos
  let hS :=
    isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos
  have hbio : ∀ j k : ℕ,
      ⟪(diagAdjointEigenvector parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos j :
          lp (fun _ : ℕ ↦ ℂ) 2),
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)⟫_ℂ = if j = k then 1 else 0 := fun j k ↦ by
    rw [coe_diagAdjointEigenvector]; exact inner_lpSingle_eq_ite j k
  have hctrl_t₂ : IsExactNullControllable S hS
      (oneInputOperator S hS parabolicUnitInput) t₂ t₂ := by
    rw [theorem3_3_zero S hS parabolicUnitInput
      (complexAdjointGenerator_diagAdjointEigenvector
        parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos)
      hbio isRieszBasis_lpSingle ht₂ isAdmissibleControl_parabolicUnitInput]
    have hfn : (fun j : ℕ ↦
        expMomentVec t₂ (parabolicDiagEigenvalue j)
          (ComplexExtrapolationSpace.extrapDualPairing S hS
            (diagAdjointEigenvector parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos j)
            parabolicUnitInput)) =
        fun n : ℕ ↦ expMomentVec t₂ (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ)) 1 := by
      funext j
      have hp : ComplexExtrapolationSpace.extrapDualPairing S hS
          (diagAdjointEigenvector parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos j)
          parabolicUnitInput = 1 := extrapDualPairing_parabolicUnitInput j
      rw [hp, parabolicDiagEigenvalue_apply]
    rw [hfn]
    exact isStronglyMinimal_expMomentVec_heat ht₂
  exact hctrl_t₂.mono_final ht₂.le le_rfl ht₁

/-- **Joint parabolic `ℓ²(ℕ, ℂ)` unbounded-control and non-vacuity witness**: for the Dirichlet
heat diagonal spectrum `parabolicDiagEigenvalue n = -((n + 1) π)²` on `ℓ²(ℕ, ℂ)`, `diagLpSemigroup`
is a contraction semigroup (`HasGrowthBound 0 1`), its extrapolation embedding `embedCLM` is not
surjective, the concrete singular input `parabolicUnitInput` lies outside `Set.range embedCLM` with
unit dual pairing in every mode and satisfies `IsAdmissibleControl`, and both the abstract
extrapolated control system (`IsExactNullControllable`) and the coordinate diagonal ODE system
(`IsDiagExactNullControllable`) are exact null-controllable for all `0 < t₂ ≤ t₁`. -/
theorem exists_parabolic_diag_extrapolation_witness :
    let S := diagLpSemigroup parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos
    let hS := isComplexLinear_diagLpSemigroup parabolicDiagEigenvalue
      parabolicDiagEigenvalue_re_nonpos
    S.HasGrowthBound 0 1 ∧
    ¬ Function.Surjective (ComplexExtrapolationSpace.embedCLM S hS) ∧
    parabolicUnitInput ∉ Set.range (ComplexExtrapolationSpace.embedCLM S hS) ∧
    IsAdmissibleControl S hS (oneInputOperator S hS parabolicUnitInput) ∧
    (∀ k : ℕ, ComplexExtrapolationSpace.extrapDualPairing S hS
      (diagAdjointEigenvector parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos k)
      parabolicUnitInput = 1) ∧
    (∀ t₁ t₂ : ℝ, 0 < t₂ → t₂ ≤ t₁ →
      IsExactNullControllable S hS (oneInputOperator S hS parabolicUnitInput) t₁ t₂ ∧
      IsDiagExactNullControllable parabolicDiagEigenvalue t₁ t₂) :=
  ⟨diagLpSemigroup_hasGrowthBound parabolicDiagEigenvalue parabolicDiagEigenvalue_re_nonpos,
    fun hsurj ↦ parabolicUnitInput_notMem_range_embedCLM (hsurj parabolicUnitInput),
    parabolicUnitInput_notMem_range_embedCLM,
    isAdmissibleControl_parabolicUnitInput,
    extrapDualPairing_parabolicUnitInput,
    fun _ _ ht₂ ht₁ ↦
      ⟨isExactNullControllable_parabolicUnitInput ht₂ ht₁,
        isDiagExactNullControllable_parabolicDiagEigenvalue ht₂ ht₁⟩⟩

end ParabolicWitness

end

end Papers.arxiv_0906_3303
