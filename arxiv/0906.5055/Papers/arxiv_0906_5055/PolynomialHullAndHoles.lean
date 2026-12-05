module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Shifang, Zhong Huaijie, Wu Junde,
   "Spectra of Upper-triangular Operator Matrix", arXiv:0906.5055,
   https://arxiv.org/abs/0906.5055. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.GreenFunction
public import Mathlib.Topology.DerivedSet
public import Papers.arxiv_0906_5055.Defs
public import Papers.arxiv_0906_5055.DrazinAscentDescent
public import Papers.arxiv_0906_5055.SVEPAndPoles
public import Papers.arxiv_0906_5055.SemiFredholmBlocks
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.Complex.RationalApproximation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Normed.Module.Dual.Adjoint

/-!
# Polynomial Hulls, Holes, Spectral Boundary Inclusions, and Proposition 4.2

Polynomially convex hull and filled-hull equivalence on compact subsets of $\mathbb{C}$, hole and
filling-in-hole defect API, closedness/compactness of operator spectra, spectral boundary
inclusions for semi-regular, Kato, and descent spectra, Banach-transpose duality between left and
right Drazin spectra, Proposition 4.2, and the polynomial-hull inclusion chain for accumulation
points of the spectrum, formalized under standard Lean axioms.

## Source correspondence (`main.tex` §4–§5)

* Polynomially convex hull $\eta(K)$ and holes (`main.tex:39-47`, `main.tex:1005-1071`):
  `holes`, `IsUnionOfHoles`, `fillingDefect`, `HasFillingInHole`, `HasGeneralizedFillingInHole`,
  `HasConvexFillingInHole`, `polynomialHull_eq_filledHull`, `polynomialHull_eq_of_frontier_subset`,
  `polynomialHull_eq_of_subset_polynomialHull`, `isUnionOfHoles_of_isOpen_of_isClosed_union`.
* Closedness/compactness and spectral boundary inclusions: `isClosed_spec`, `isCompact_spec`,
  `isClosed_essentialSpec`, `isCompact_essentialSpec`, `isClosed_weylSpec`, `isCompact_weylSpec`,
  `isClosed_browderSpec`, `isCompact_browderSpec`, `isClosed_drazinSpec`, `isCompact_drazinSpec`,
  `frontier_spec_subset_semiRegularSpec`, `frontier_browderSpec_subset_katoSpec`,
  `frontier_drazinSpec_subset_descentSpec`, `leftDrazinSpec_eq_rightDrazinSpec_precomp`.
* Proposition 4.2 (`main.tex:1010-1071`): `proposition4_2_i`, `proposition4_2_ii`,
  `proposition4_2_iii`.
* Accumulation-point inclusion and hull chain (`main.tex:1488-1491`):
  `acc_spec_subset_drazinSpec`, `spec_browder_drazin_acc_hull_chain`.
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Submodule Module.End Filter Polynomial
open scoped Topology Polynomial

public noncomputable section

/-! ### 1. Polynomial Hull, Holes, and Filling-in-Hole Defect Sets -/

section PolynomialHullAndHoles

/-- The union of all bounded components (holes) of $\mathbb{C} \setminus K$. -/
def holes (K : Set ℂ) : Set ℂ := TauCeti.filledHull K \ K

theorem holes_def (K : Set ℂ) : holes K = TauCeti.filledHull K \ K := by rfl

@[simp, grind =] theorem mem_holes_iff {K : Set ℂ} {z : ℂ} :
    z ∈ holes K ↔ z ∈ TauCeti.filledHull K ∧ z ∉ K := Iff.rfl

/-- `W` is a union of holes of `K` if `W ⊆ holes K` and `W` is saturated under connected components
of `Kᶜ`. -/
def IsUnionOfHoles (W K : Set ℂ) : Prop :=
  W ⊆ holes K ∧ ∀ z ∈ W, connectedComponentIn Kᶜ z ⊆ W

theorem isUnionOfHoles_def (W K : Set ℂ) :
    IsUnionOfHoles W K = (W ⊆ holes K ∧ ∀ z ∈ W, connectedComponentIn Kᶜ z ⊆ W) := by rfl

@[simp, grind =] theorem isUnionOfHoles_iff {W K : Set ℂ} :
    IsUnionOfHoles W K ↔ W ⊆ holes K ∧ ∀ z ∈ W, connectedComponentIn Kᶜ z ⊆ W := Iff.rfl

/-- The spectral filling-in-hole defect set $(\sigma_*(A) \cup \sigma_*(B)) \setminus \sigma_*(M_C)$
expressed in set-level form. -/
def fillingDefect (SA SB SM : Set ℂ) : Set ℂ := (SA ∪ SB) \ SM

theorem fillingDefect_def (SA SB SM : Set ℂ) :
    fillingDefect SA SB SM = (SA ∪ SB) \ SM := by rfl

@[simp, grind =] theorem mem_fillingDefect_iff {SA SB SM : Set ℂ} {z : ℂ} :
    z ∈ fillingDefect SA SB SM ↔ (z ∈ SA ∨ z ∈ SB) ∧ z ∉ SM := Iff.rfl

/-- The filling-in-hole property for spectral sets `(SA, SB, SM)`:
`SA ∪ SB = SM ∪ W` with `W = fillingDefect SA SB SM` a union of holes in `SM` contained in
`SA ∩ SB`. -/
def HasFillingInHole (SA SB SM : Set ℂ) : Prop :=
  SA ∪ SB = SM ∪ fillingDefect SA SB SM ∧
    IsUnionOfHoles (fillingDefect SA SB SM) SM ∧
    fillingDefect SA SB SM ⊆ SA ∩ SB

theorem hasFillingInHole_def (SA SB SM : Set ℂ) :
    HasFillingInHole SA SB SM =
      (SA ∪ SB = SM ∪ fillingDefect SA SB SM ∧
        IsUnionOfHoles (fillingDefect SA SB SM) SM ∧
        fillingDefect SA SB SM ⊆ SA ∩ SB) := by rfl

@[simp, grind =] theorem hasFillingInHole_iff {SA SB SM : Set ℂ} :
    HasFillingInHole SA SB SM ↔
      SA ∪ SB = SM ∪ fillingDefect SA SB SM ∧
        IsUnionOfHoles (fillingDefect SA SB SM) SM ∧
        fillingDefect SA SB SM ⊆ SA ∩ SB := Iff.rfl

/-- The generalized filling-in-hole property: `SA ∪ SB = SM ∪ W` with `W ⊆ holes SM`. -/
def HasGeneralizedFillingInHole (SA SB SM : Set ℂ) : Prop :=
  SA ∪ SB = SM ∪ fillingDefect SA SB SM ∧ fillingDefect SA SB SM ⊆ holes SM

theorem hasGeneralizedFillingInHole_def (SA SB SM : Set ℂ) :
    HasGeneralizedFillingInHole SA SB SM =
      (SA ∪ SB = SM ∪ fillingDefect SA SB SM ∧ fillingDefect SA SB SM ⊆ holes SM) := by rfl

@[simp, grind =] theorem hasGeneralizedFillingInHole_iff {SA SB SM : Set ℂ} :
    HasGeneralizedFillingInHole SA SB SM ↔
      SA ∪ SB = SM ∪ fillingDefect SA SB SM ∧ fillingDefect SA SB SM ⊆ holes SM := Iff.rfl

/-- The polynomially convex filling-in-hole property: $\eta(S_A \cup S_B) = \eta(S_M)$. -/
def HasConvexFillingInHole (SA SB SM : Set ℂ) : Prop :=
  Complex.polynomialHull (SA ∪ SB) = Complex.polynomialHull SM

theorem hasConvexFillingInHole_def (SA SB SM : Set ℂ) :
    HasConvexFillingInHole SA SB SM =
      (Complex.polynomialHull (SA ∪ SB) = Complex.polynomialHull SM) := by rfl

@[simp, grind =] theorem hasConvexFillingInHole_iff {SA SB SM : Set ℂ} :
    HasConvexFillingInHole SA SB SM ↔
      Complex.polynomialHull (SA ∪ SB) = Complex.polynomialHull SM := Iff.rfl

/-- Idempotence of the planar polynomial hull `Complex.polynomialHull`. -/
theorem polynomialHull_polynomialHull (K : Set ℂ) :
    Complex.polynomialHull (Complex.polynomialHull K) = Complex.polynomialHull K := by
  refine Subset.antisymm (fun z hz Q c hc ↦ hz Q c fun w hw ↦ hw Q c hc)
    (Complex.subset_polynomialHull _)

/-- The filled hull of a compact subset of $\mathbb{C}$ is compact. -/
theorem isCompact_filledHull {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (TauCeti.filledHull K) := by
  have hnoncomp : ∀ x : ℂ, ¬ IsCompact (connectedComponent x) := by
    intro x hcomp
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hcomp
    have hbdd : Bornology.IsBounded (Set.univ : Set ℂ) := hcomp.isBounded
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
    have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR (mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at hmem
    linarith [le_max_left R 0]
  have hEq : TauCeti.filledHull K =
      {x : ℂ | IsCompact (closure (connectedComponentIn Kᶜ x))} := by
    ext x
    rw [TauCeti.mem_filledHull_iff, mem_ofPred_eq, Metric.isCompact_iff_isClosed_bounded]
    exact ⟨fun hb ↦ ⟨isClosed_closure, hb.closure⟩,
      fun ⟨_, hb⟩ ↦ hb.subset subset_closure⟩
  rw [hEq]
  exact hK.isCompact_setOf_isCompact_closure_connectedComponentIn_compl hnoncomp

/-- For every compact subset $K \subseteq \mathbb{C}$, the univariate polynomial hull coincides
with the topological filled hull `TauCeti.filledHull K`. -/
theorem polynomialHull_eq_filledHull {K : Set ℂ} (hK : IsCompact K) :
    Complex.polynomialHull K = TauCeti.filledHull K := by
  refine Subset.antisymm ?_ ?_
  · intro z hz
    by_contra hnot
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall z
    set M : ℝ := max R 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hε : 0 < (2 * M)⁻¹ := by positivity
    obtain ⟨Q, hQ⟩ :=
      Complex.exists_polynomial_eval_norm_sub_lt_of_notMem_filledHull hK hnot 1 hε
    let P : ℂ[X] := 1 - (Polynomial.X - Polynomial.C z) * Q
    have hbound : ∀ w ∈ K, ‖P.eval w‖ ≤ 2⁻¹ := by
      intro w hw
      have hwne : w - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hnot (h ▸ TauCeti.subset_filledHull hw)
      have hPw : P.eval w = (w - z) * ((w - z)⁻¹ - Q.eval w) := by
        simp only [P, eval_sub, eval_one, eval_mul, eval_X, eval_C]
        rw [mul_sub, mul_inv_cancel₀ hwne]
      have hdist : ‖w - z‖ ≤ M := by
        have h1 : ‖w - z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hw
        exact h1.trans (le_max_left R 1)
      have hq : ‖(w - z)⁻¹ - Q.eval w‖ < (2 * M)⁻¹ := by
        simpa [pow_one] using hQ w hw
      rw [hPw, norm_mul]
      calc ‖w - z‖ * ‖(w - z)⁻¹ - Q.eval w‖
          ≤ M * (2 * M)⁻¹ :=
            mul_le_mul hdist hq.le (norm_nonneg _) hM.le
        _ = 2⁻¹ := by rw [mul_inv, ← mul_assoc, mul_comm M (2 : ℝ)⁻¹, mul_assoc,
            mul_inv_cancel₀ hM.ne', mul_one]
    have hPz : ‖P.eval z‖ ≤ 2⁻¹ := hz P (2⁻¹) hbound
    have hPz1 : P.eval z = 1 := by simp [P]
    rw [hPz1, norm_one] at hPz
    norm_num at hPz
  · intro z hz Q c hc
    by_cases hzK : z ∈ K
    · exact hc z hzK
    · have hzU : z ∈ TauCeti.filledHull K \ K := ⟨hz, hzK⟩
      have hUbdd : Bornology.IsBounded (TauCeti.filledHull K \ K) :=
        (isCompact_filledHull hK).isBounded.subset sdiff_subset
      have hfr : frontier (TauCeti.filledHull K \ K) ⊆ K :=
        hK.isClosed.frontier_filledHull_sdiff_subset
      have hd : DiffContOnCl ℂ (fun w : ℂ ↦ Q.eval w) (TauCeti.filledHull K \ K) :=
        Q.differentiable.diffContOnCl
      exact Complex.norm_le_of_forall_mem_frontier_norm_le hUbdd hd
        (fun w hw ↦ hc w (hfr hw)) (subset_closure hzU)

/-- If $K \subseteq L$ with $L$ compact and $\partial L \subseteq K$, then
$\eta(K) = \eta(L)$. -/
theorem polynomialHull_eq_of_frontier_subset {K L : Set ℂ} (hL : IsCompact L) (hKL : K ⊆ L)
    (hfr : frontier L ⊆ K) : Complex.polynomialHull K = Complex.polynomialHull L := by
  refine Subset.antisymm (Complex.polynomialHull_mono hKL) ?_
  have hLsub : L ⊆ Complex.polynomialHull K := by
    intro z hz Q c hc
    exact Complex.norm_le_of_forall_mem_frontier_norm_le hL.isBounded Q.differentiable.diffContOnCl
      (fun w hw ↦ hc w (hfr hw)) (subset_closure hz)
  exact (Complex.polynomialHull_mono hLsub).trans (polynomialHull_polynomialHull K).subset

/-- If $K \subseteq L \subseteq \eta(K)$, then $\eta(L) = \eta(K)$. -/
theorem polynomialHull_eq_of_subset_polynomialHull {K L : Set ℂ} (hKL : K ⊆ L)
    (hLsub : L ⊆ Complex.polynomialHull K) :
    Complex.polynomialHull L = Complex.polynomialHull K :=
  Subset.antisymm
    ((Complex.polynomialHull_mono hLsub).trans (polynomialHull_polynomialHull K).subset)
    (Complex.polynomialHull_mono hKL)

/-- If `W` is open, bounded, disjoint from `K`, and `W ∪ K` is closed, then `W` is a union of
holes of `K`. -/
theorem isUnionOfHoles_of_isOpen_of_isClosed_union {K W : Set ℂ} (hW_disj : Disjoint W K)
    (hW_open : IsOpen W) (hW_bdd : Bornology.IsBounded W) (hWK_closed : IsClosed (W ∪ K)) :
    IsUnionOfHoles W K := by
  refine ⟨?_, ?_⟩
  · intro z hz
    refine ⟨?_, Set.disjoint_left.mp hW_disj hz⟩
    refine TauCeti.subset_filledHull_of_frontier_subset hW_bdd ?_ hz
    intro w ⟨hw_clos, hw_nint⟩
    have hw_notW : w ∉ W := by rwa [hW_open.interior_eq] at hw_nint
    have hw_union : w ∈ W ∪ K := hWK_closed.closure_eq ▸ closure_mono subset_union_left hw_clos
    exact hw_union.resolve_left hw_notW
  · intro z hz
    have hdisj_open : Disjoint W (W ∪ K)ᶜ :=
      disjoint_compl_right.mono_right (compl_subset_compl.mpr subset_union_left)
    have hsub : connectedComponentIn Kᶜ z ⊆ W ∪ (W ∪ K)ᶜ := by
      intro w hw
      by_cases hwW : w ∈ W
      · exact Or.inl hwW
      · refine Or.inr ?_
        rw [mem_compl_iff, mem_union, not_or]
        exact ⟨hwW, connectedComponentIn_subset Kᶜ z hw⟩
    have hne : (connectedComponentIn Kᶜ z ∩ W).Nonempty :=
      ⟨z, mem_connectedComponentIn (Set.disjoint_left.mp hW_disj hz), hz⟩
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hW_open
      hWK_closed.isOpen_compl hdisj_open hsub hne

/-- The filling-in-hole property implies the generalized filling-in-hole property. -/
theorem hasGeneralizedFillingInHole_of_hasFillingInHole {SA SB SM : Set ℂ}
    (h : HasFillingInHole SA SB SM) : HasGeneralizedFillingInHole SA SB SM :=
  ⟨h.1, h.2.1.1⟩

/-- The generalized filling-in-hole property implies the polynomially convex filling-in-hole
property when `SM` is compact. -/
theorem hasConvexFillingInHole_of_hasGeneralizedFillingInHole {SA SB SM : Set ℂ}
    (hSM : IsCompact SM) (h : HasGeneralizedFillingInHole SA SB SM) :
    HasConvexFillingInHole SA SB SM := by
  rw [hasConvexFillingInHole_iff]
  have hsub1 : SM ⊆ SA ∪ SB := by rw [h.1]; exact subset_union_left
  have hsub2 : SA ∪ SB ⊆ Complex.polynomialHull SM := by
    rw [h.1, polynomialHull_eq_filledHull hSM]
    exact union_subset TauCeti.subset_filledHull (h.2.trans sdiff_subset)
  exact polynomialHull_eq_of_subset_polynomialHull hsub1 hsub2

end PolynomialHullAndHoles

/-! ### 2. Closedness, Compactness, and Accumulation Points of Spectra -/

section ClosednessAndCompactness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem isClosed_spec (T : X →L[ℂ] X) : IsClosed (spec T) := by
  rw [spec_eq_spectrum]; exact spectrum.isClosed T

theorem isCompact_spec (T : X →L[ℂ] X) : IsCompact (spec T) := by
  rw [spec_eq_spectrum]; exact spectrum.isCompact T

theorem isClosed_essentialSpec (T : X →L[ℂ] X) : IsClosed (essentialSpec T) := by
  rw [essentialSpec_eq_essentialSpectrum]; exact isClosed_essentialSpectrum T

theorem isCompact_essentialSpec (T : X →L[ℂ] X) : IsCompact (essentialSpec T) := by
  rw [essentialSpec_eq_essentialSpectrum]; exact isCompact_essentialSpectrum T

theorem isClosed_weylSpec (T : X →L[ℂ] X) : IsClosed (weylSpec T) := by
  rw [weylSpec_eq_weylSpectrum]; exact isClosed_weylSpectrum T

theorem isCompact_weylSpec (T : X →L[ℂ] X) : IsCompact (weylSpec T) := by
  rw [weylSpec_eq_weylSpectrum]; exact isCompact_weylSpectrum T

theorem isClosed_browderSpec (T : X →L[ℂ] X) : IsClosed (browderSpec T) := by
  rw [browderSpec_eq_browderSpectrum, browderSpectrum_eq_iInter_commute_compact]
  exact isClosed_iInter fun _ ↦ spectrum.isClosed _

theorem isCompact_browderSpec (T : X →L[ℂ] X) : IsCompact (browderSpec T) :=
  (isCompact_spec T).of_isClosed_subset (isClosed_browderSpec T) (browderSpec_subset_spec T)

private lemma exists_punctured_ball_disjoint_spec_of_notMem_drazinSpec {T : X →L[ℂ] X} {μ : ℂ}
    (hμ : μ ∉ drazinSpec T) :
    ∃ ε > 0, ∀ ν ∈ Metric.ball μ ε, ν ≠ μ → IsUnit (T - ν • ContinuousLinearMap.id ℂ X) := by
  rw [mem_drazinSpec_iff, not_not] at hμ
  obtain ⟨ε, hε, hball⟩ := hμ.isGeneralizedDrazinInvertible.exists_isUnit_smul_sub
  refine ⟨ε, hε, fun ν hν hne ↦ ?_⟩
  have hc_pos : 0 < ‖ν - μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hc_lt : ‖ν - μ‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hν
  have hu := hball (ν - μ) hc_pos hc_lt
  have heq : (ν - μ) • (1 : X →L[ℂ] X) - (T - μ • ContinuousLinearMap.id ℂ X) =
      -(T - ν • ContinuousLinearMap.id ℂ X) := by
    ext x; simp [sub_smul]
  rw [heq, IsUnit.neg_iff] at hu
  exact hu

theorem isClosed_drazinSpec (T : X →L[ℂ] X) : IsClosed (drazinSpec T) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro μ hμ
  obtain ⟨ε, hε, hball⟩ := exists_punctured_ball_disjoint_spec_of_notMem_drazinSpec hμ
  refine ⟨ε, hε, fun ν hν ↦ ?_⟩
  by_cases hEq : ν = μ
  · exact hEq ▸ hμ
  · rw [mem_compl_iff, mem_drazinSpec_iff, not_not]
    exact (hball ν hν hEq).isDrazinInvertible

theorem isCompact_drazinSpec (T : X →L[ℂ] X) : IsCompact (drazinSpec T) :=
  (isCompact_spec T).of_isClosed_subset (isClosed_drazinSpec T)
    ((drazinSpec_subset_browderSpec T).trans (browderSpec_subset_spec T))

/-- Every accumulation point of $\sigma(T)$ lies in the Drazin spectrum $\sigma_D(T)$
(`main.tex:1488-1489`). -/
theorem acc_spec_subset_drazinSpec (T : X →L[ℂ] X) : derivedSet (spec T) ⊆ drazinSpec T := by
  intro μ hμ
  by_contra hnotD
  obtain ⟨ε, hε, hball⟩ := exists_punctured_ball_disjoint_spec_of_notMem_drazinSpec hnotD
  rw [mem_derivedSet, accPt_iff_frequently_nhdsNE] at hμ
  have hev : ∀ᶠ ν in 𝓝[≠] μ, ν ∉ spec T := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds μ hε), self_mem_nhdsWithin] with
      ν h1 h2
    rw [mem_spec_iff, not_not]
    exact hball ν h1 h2
  exact hμ hev

/-- The polynomial-hull inclusion chain
$\eta(\mathrm{acc}\,\sigma(T)) \subseteq \eta(\sigma_D(T)) \subseteq \eta(\sigma_b(T))
\subseteq \eta(\sigma(T))$ (`main.tex:1488-1491`). -/
theorem spec_browder_drazin_acc_hull_chain (T : X →L[ℂ] X) :
    Complex.polynomialHull (derivedSet (spec T)) ⊆ Complex.polynomialHull (drazinSpec T) ∧
      Complex.polynomialHull (drazinSpec T) ⊆ Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (browderSpec T) ⊆ Complex.polynomialHull (spec T) :=
  ⟨Complex.polynomialHull_mono (acc_spec_subset_drazinSpec T),
    Complex.polynomialHull_mono (drazinSpec_subset_browderSpec T),
    Complex.polynomialHull_mono (browderSpec_subset_spec T)⟩

end ClosednessAndCompactness

/-! ### 3. Boundary Inclusions and Left/Right Drazin Duality -/

section BoundaryAndDuality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma isClosed_range_pow_of_isSemiRegular {A : X →L[ℂ] X} (hA : IsSemiRegular A) (n : ℕ) :
    IsClosed ((LinearMap.range (A.toLinearMap ^ n) : Submodule ℂ X) : Set X) := by
  rw [isSemiRegular_iff_hyperrange] at hA
  induction n with
  | zero =>
    have htop : LinearMap.range (A.toLinearMap ^ 0) = ⊤ := by
      rw [pow_zero, LinearMap.range_eq_top]
      exact fun x ↦ ⟨x, rfl⟩
    rw [htop]; exact isClosed_univ
  | succ n ih =>
    let _ : CompleteSpace A.range := hA.1.completeSpace_coe
    have hopen : IsOpenMap A.rangeRestrict :=
      A.rangeRestrict.isOpenMap A.surjective_rangeRestrict
    let S : Set X := (LinearMap.range (A.toLinearMap ^ n) : Submodule ℂ X)
    let U : Set A.range := A.rangeRestrict '' Sᶜ
    have hU_open : IsOpen U := hopen Sᶜ ih.isOpen_compl
    have hcompl : Uᶜ = Subtype.val ⁻¹' (LinearMap.range (A.toLinearMap ^ (n + 1)) : Set X) := by
      ext ⟨y, hy⟩
      simp only [U, mem_compl_iff, mem_image, mem_preimage, SetLike.mem_coe, not_exists, not_and]
      constructor
      · intro h
        obtain ⟨x, hx⟩ := hy
        have hxS : x ∈ S := by
          by_contra hxnot
          exact h x hxnot (Subtype.ext hx)
        obtain ⟨u, hu⟩ := hxS
        refine ⟨u, ?_⟩
        rw [pow_succ', mul_apply_eq_comp, hu]; exact hx
      · rintro ⟨u, hu⟩ x hxnot hAx
        apply hxnot
        have hAx' : A x = y := congrArg Subtype.val hAx
        have hdiff : x - (A.toLinearMap ^ n) u ∈ A.ker := by
          rw [LinearMap.mem_ker]
          change A (x - (A.toLinearMap ^ n) u) = 0
          rw [map_sub, hAx',
            show A ((A.toLinearMap ^ n) u) = (A.toLinearMap ^ (n + 1)) u from by
              rw [pow_succ', mul_apply_eq_comp]; rfl,
            hu, sub_self]
        have hmem_n : x - (A.toLinearMap ^ n) u ∈ LinearMap.range (A.toLinearMap ^ n) :=
          (Submodule.mem_iInf _).mp (hA.2 hdiff) n
        have hsum : x = (x - (A.toLinearMap ^ n) u) + (A.toLinearMap ^ n) u := by abel
        rw [hsum]
        exact Submodule.add_mem _ hmem_n ⟨u, rfl⟩
    have hclosed_sub : IsClosed (Subtype.val ⁻¹'
        (LinearMap.range (A.toLinearMap ^ (n + 1)) : Set X) : Set A.range) :=
      hcompl ▸ hU_open.isClosed_compl
    have hsub_range : (LinearMap.range (A.toLinearMap ^ (n + 1)) : Set X) ⊆ (A.range : Set X) := by
      rintro _ ⟨u, rfl⟩
      exact ⟨(A.toLinearMap ^ n) u, by rw [pow_succ', mul_apply_eq_comp]⟩
    have himg : Subtype.val '' (Subtype.val ⁻¹'
        (LinearMap.range (A.toLinearMap ^ (n + 1)) : Set X) : Set A.range) =
        (LinearMap.range (A.toLinearMap ^ (n + 1)) : Set X) := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe_subtype]
      exact hsub_range
    rw [← himg]
    exact hA.1.isClosedEmbedding_subtypeVal.isClosedMap _ hclosed_sub

private lemma ker_le_analyticCore_of_isSemiRegular {A : X →L[ℂ] X} (hA : IsSemiRegular A) :
    A.ker ≤ A.analyticCore := by
  have hA' := isSemiRegular_iff_hyperrange.mp hA
  have hH_closed : IsClosed (A.hyperrange : Set X) := by
    rw [hyperrange_def, Submodule.coe_iInf]
    exact isClosed_iInter fun n ↦ isClosed_range_pow_of_isSemiRegular hA n
  let _ : CompleteSpace A.hyperrange := hH_closed.completeSpace_coe
  let AH : A.hyperrange →L[ℂ] A.hyperrange := A.restrict (mapsTo_hyperrange A)
  have hAH_surj : Function.Surjective AH := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ : y ∈ LinearMap.range (A.toLinearMap ^ 1) :=
      (Submodule.mem_iInf _).mp (hyperrange_def A ▸ hy) 1
    rw [pow_one] at hx
    have hxH : x ∈ A.hyperrange := by
      rw [hyperrange_def, Submodule.mem_iInf]
      intro n
      obtain ⟨u, hu⟩ : y ∈ LinearMap.range (A.toLinearMap ^ (n + 1)) :=
        (Submodule.mem_iInf _).mp (hyperrange_def A ▸ hy) (n + 1)
      have hdiff : x - (A.toLinearMap ^ n) u ∈ A.ker := by
        rw [LinearMap.mem_ker]
        change A (x - (A.toLinearMap ^ n) u) = 0
        rw [map_sub, show A x = y from hx,
          show A ((A.toLinearMap ^ n) u) = (A.toLinearMap ^ (n + 1)) u from by
            rw [pow_succ', mul_apply_eq_comp]; rfl,
          hu, sub_self]
      have hmem_n : x - (A.toLinearMap ^ n) u ∈ LinearMap.range (A.toLinearMap ^ n) :=
        (Submodule.mem_iInf _).mp (hA'.2 hdiff) n
      have hsum : x = (x - (A.toLinearMap ^ n) u) + (A.toLinearMap ^ n) u := by abel
      rw [hsum]
      exact Submodule.add_mem _ hmem_n ⟨u, rfl⟩
    exact ⟨⟨x, hxH⟩, Subtype.ext hx⟩
  obtain ⟨C, hC, hpre⟩ := AH.exists_preimage_norm_le hAH_surj
  intro x₀ hx₀
  choose next hnext_eq hnext_norm using hpre
  let u : ℕ → A.hyperrange := Nat.rec ⟨x₀, hA'.2 hx₀⟩ (fun _ prev ↦ next prev)
  have hu_norm (n : ℕ) : ‖(u n).1‖ ≤ C ^ n * ‖x₀‖ := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      calc ‖(u (n + 1)).1‖ = ‖u (n + 1)‖ := rfl
        _ ≤ C * ‖u n‖ := hnext_norm (u n)
        _ ≤ C * (C ^ n * ‖x₀‖) := mul_le_mul_of_nonneg_left ih hC.le
        _ = C ^ (n + 1) * ‖x₀‖ := by rw [pow_succ', mul_assoc]
  exact mem_analyticCore_iff.mpr ⟨fun n ↦ (u n).1, C, hC, rfl,
    fun n ↦ congrArg Subtype.val (hnext_eq (u n)), hu_norm⟩

/-- The topological boundary of $\sigma(T)$ is contained in the semi-regular spectrum
$\sigma_{se}(T)$ (`main.tex:1037`). -/
theorem frontier_spec_subset_semiRegularSpec (T : X →L[ℂ] X) :
    frontier (spec T) ⊆ semiRegularSpec T := by
  intro μ hμ
  by_contra hnot
  rw [mem_semiRegularSpec_iff, not_not] at hnot
  set A := T - μ • ContinuousLinearMap.id ℂ X
  have hnot_bb : ¬ IsBoundedBelowOp A :=
    mem_approxPointSpec_iff.mp (frontier_spec_subset_approxPointSpec_inter_defectSpec T hμ).1
  have hnot_inj : ¬ Function.Injective A := fun hinj ↦
    hnot_bb (isBoundedBelowOp_iff.mpr ⟨hinj, (isSemiRegular_iff.mp hnot).1⟩)
  have hker_ne : A.ker ≠ ⊥ := fun hbot ↦ hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨x₀, hx₀_ker, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hx₀_core : x₀ ∈ A.analyticCore := ker_le_analyticCore_of_isSemiRegular hnot hx₀_ker
  obtain ⟨u, c, hc, hu0, huA, hub⟩ := mem_analyticCore_iff.mp hx₀_core
  set δ : ℝ := (2 * c)⁻¹
  have hδ : 0 < δ := by positivity
  let f : ℂ → X := fun z ↦ ∑' n : ℕ, (z - μ) ^ n • u n
  have hmul_lt (z : ℂ) (hz : z ∈ Metric.ball μ δ) : ‖z - μ‖ * c < 2⁻¹ := by
    have hnorm : ‖z - μ‖ < (2 * c)⁻¹ := dist_eq_norm z μ ▸ Metric.mem_ball.mp hz
    calc ‖z - μ‖ * c < (2 * c)⁻¹ * c := mul_lt_mul_of_pos_right hnorm hc
      _ = 2⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  have hbd (z : ℂ) (hz : z ∈ Metric.ball μ δ) (n : ℕ) :
      ‖(z - μ) ^ n • u n‖ ≤ (2 : ℝ)⁻¹ ^ n * ‖x₀‖ := by
    rw [norm_smul, norm_pow]
    calc ‖z - μ‖ ^ n * ‖u n‖ ≤ ‖z - μ‖ ^ n * (c ^ n * ‖x₀‖) :=
          mul_le_mul_of_nonneg_left (hub n) (by positivity)
      _ = (‖z - μ‖ * c) ^ n * ‖x₀‖ := by rw [mul_pow, mul_assoc]
      _ ≤ (2 : ℝ)⁻¹ ^ n * ‖x₀‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hmul_lt z hz).le n)
            (norm_nonneg _)
  have hsum_geom : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * ‖x₀‖ :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right ‖x₀‖
  have hsumm (z : ℂ) (hz : z ∈ Metric.ball μ δ) : Summable fun n : ℕ ↦ (z - μ) ^ n • u n :=
    Summable.of_norm_bounded hsum_geom (hbd z hz)
  have hf_cont : ContinuousOn f (Metric.ball μ δ) :=
    continuousOn_tsum (fun n ↦ by fun_prop) hsum_geom (fun n z hz ↦ hbd z hz n)
  have hf_at : ContinuousAt f μ :=
    hf_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hfμ : f μ = x₀ := by
    dsimp [f]
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
    simpa only [sub_self, pow_zero, one_smul] using hu0
  have hfker (z : ℂ) (hz : z ∈ Metric.ball μ δ) :
      (T - z • ContinuousLinearMap.id ℂ X) (f z) = 0 := by
    have hs := hsumm z hz
    have hTz : T - z • ContinuousLinearMap.id ℂ X =
        A - (z - μ) • ContinuousLinearMap.id ℂ X := by ext y; simp [A, sub_smul]
    have hAs : Summable fun n : ℕ ↦ A ((z - μ) ^ n • u n) := hs.map A A.continuous
    have hsm : (z - μ) • f z = ∑' n : ℕ, (z - μ) ^ (n + 1) • u n := by
      have h1 := ((z - μ) • ContinuousLinearMap.id ℂ X).map_tsum hs
      simp only [smul_apply, id_apply] at h1
      rw [h1]
      exact tsum_congr fun n ↦ by rw [smul_smul, pow_succ']
    have hterm : (∑' n : ℕ, A ((z - μ) ^ (n + 1) • u (n + 1))) =
        ∑' n : ℕ, (z - μ) ^ (n + 1) • u n :=
      tsum_congr fun n ↦ by rw [map_smul, huA n]
    rw [hTz, sub_apply, smul_apply, id_apply, A.map_tsum hs, hAs.tsum_eq_zero_add,
      pow_zero, one_smul, hu0, show A x₀ = 0 from hx₀_ker, zero_add, hterm, hsm, sub_self]
  have hU_nhds : Metric.ball μ δ ∩ {z : ℂ | f z ≠ 0} ∈ 𝓝 μ :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
      (hf_at.eventually_ne (hfμ.symm ▸ hx₀_ne))
  have hμ_clos_compl : μ ∈ closure (spec T)ᶜ := (frontier_eq_closure_inter_closure.subset hμ).2
  obtain ⟨z, ⟨hz_ball, hz_ne⟩, hz_res⟩ := mem_closure_iff_nhds.mp hμ_clos_compl _ hU_nhds
  rw [mem_compl_iff, mem_spec_iff, not_not, isUnit_iff_bijective] at hz_res
  exact hz_ne (hz_res.1 ((hfker z hz_ball).trans (map_zero _).symm))

private lemma isUnit_one_add_comp_of_rev {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : F →L[ℂ] E) (R : E →L[ℂ] F)
    (h : IsUnit (1 + R.comp L)) : IsUnit (1 + L.comp R) := by
  obtain ⟨u, hu⟩ := h
  let S : F →L[ℂ] F := ↑u⁻¹
  have hSL : S.comp (1 + R.comp L) = 1 := by
    rw [← ContinuousLinearMap.mul_def, ← hu]; exact u.inv_mul
  have hRS : (1 + R.comp L).comp S = 1 := by
    rw [← ContinuousLinearMap.mul_def, ← hu]; exact u.mul_inv
  let W : E →L[ℂ] E := 1 - L.comp (S.comp R)
  refine ⟨⟨1 + L.comp R, W, ?_, ?_⟩, rfl⟩
  · change (1 + L.comp R).comp (1 - L.comp (S.comp R)) = 1
    ext x
    have h1 : R (L (S (R x))) = R x - S (R x) := by
      have h' := DFunLike.congr_fun hRS (R x)
      simp only [comp_apply, add_apply, one_apply_eq_self] at h'
      exact eq_sub_of_add_eq' h'
    simp only [comp_apply, add_apply, sub_apply, one_apply_eq_self, map_sub, h1]
    abel
  · change (1 - L.comp (S.comp R)).comp (1 + L.comp R) = 1
    ext x
    have h1 : S (R (L (R x))) = R x - S (R x) := by
      have h' := DFunLike.congr_fun hSL (R x)
      simp only [comp_apply, add_apply, one_apply_eq_self, map_add] at h'
      exact eq_sub_of_add_eq' h'
    simp only [comp_apply, add_apply, sub_apply, one_apply_eq_self, map_add, h1, map_sub]
    abel

omit [CompleteSpace X] in
private lemma isUnit_one_add_comp_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (U : V →L[ℂ] X) (P : X →L[ℂ] V) :
    IsUnit (1 + U.comp P) ↔ IsUnit (1 + P.comp U) :=
  ⟨isUnit_one_add_comp_of_rev P U, isUnit_one_add_comp_of_rev U P⟩

private lemma isBrowder_of_isWeyl_of_mem_closure_compl_spec {T : X →L[ℂ] X} {μ : ℂ}
    (hW : (T - μ • ContinuousLinearMap.id ℂ X).IsWeyl) (hclos : μ ∈ closure (spec T)ᶜ) :
    (T - μ • ContinuousLinearMap.id ℂ X).IsBrowder := by
  set A := T - μ • ContinuousLinearMap.id ℂ X
  obtain ⟨U, R, hU, hR, hAeq⟩ := isWeyl_iff_exists_isUnit_add_hasFiniteRange.mp hW
  obtain ⟨u, hu⟩ := hU
  let B : ℂ → X →L[ℂ] X := fun z ↦ U - (z - μ) • ContinuousLinearMap.id ℂ X
  have hB_cont : Continuous B := by
    dsimp [B]; fun_prop
  have hBμ : B μ = U := by simp [B]
  have hopen_u : IsOpen {z : ℂ | IsUnit (B z)} :=
    Units.isOpen.preimage hB_cont
  have hμ_in : μ ∈ {z : ℂ | IsUnit (B z)} := by rw [mem_ofPred_eq, hBμ]; exact ⟨u, hu⟩
  obtain ⟨r, hr, hball_u⟩ := Metric.isOpen_iff.mp hopen_u μ hμ_in
  have : FiniteDimensional ℂ R.range :=
    Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp hR)
  let V := R.range
  let ι : V →L[ℂ] X := V.subtypeL
  let P : X →L[ℂ] V := R.rangeRestrict
  have hR_eq : R = ι.comp P := ContinuousLinearMap.ext fun _ ↦ rfl
  let M : ℂ → V →L[ℂ] V := fun z ↦ 1 + P.comp ((Ring.inverse (B z)).comp ι)
  let d : ℂ → ℂ := fun z ↦ LinearMap.det (M z).toLinearMap
  have hB_an : AnalyticOnNhd ℂ B (Metric.ball μ r) := by
    intro z _
    have h1 : AnalyticAt ℂ (fun _ : ℂ ↦ U) z := analyticAt_const
    have h2 : AnalyticAt ℂ (fun w : ℂ ↦ (w - μ) • ContinuousLinearMap.id ℂ X) z :=
      (analyticAt_id.sub analyticAt_const).smul analyticAt_const
    exact h1.sub h2
  have hinv_an : AnalyticOnNhd ℂ (fun z ↦ Ring.inverse (B z)) (Metric.ball μ r) := by
    intro z hz
    obtain ⟨uz, huz⟩ := hball_u hz
    have hinv : AnalyticAt ℂ Ring.inverse (B z) := huz ▸ analyticAt_inverse uz
    exact hinv.comp (hB_an z hz)
  let Φ : (X →L[ℂ] X) →L[ℂ] (V →L[ℂ] V) :=
    (ContinuousLinearMap.compL ℂ V X V P).comp
      ((ContinuousLinearMap.compL ℂ V X X).flip ι)
  have hM_eq (z : ℂ) : M z = 1 + Φ (Ring.inverse (B z)) := rfl
  have hM_an : AnalyticOnNhd ℂ M (Metric.ball μ r) := by
    intro z hz
    have hΦ : AnalyticAt ℂ (fun w ↦ Φ (Ring.inverse (B w))) z :=
      (Φ.analyticAt _).comp (hinv_an z hz)
    have hM_fun : M = (fun _ ↦ (1 : V →L[ℂ] V)) + fun w ↦ Φ (Ring.inverse (B w)) :=
      funext hM_eq
    rw [hM_fun]
    exact analyticAt_const.add hΦ
  let b := Module.finBasis ℂ V
  have hd_an : AnalyticOnNhd ℂ d (Metric.ball μ r) := by
    have hdet_eq (z : ℂ) :
        d z = ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ V)),
          (Equiv.Perm.sign σ : ℂ) *
            ∏ i : Fin (Module.finrank ℂ V), b.repr ((M z) (b i)) (σ i) := by
      dsimp [d]
      rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact LinearMap.toMatrix_apply b b (M z).toLinearMap (σ i) i
    intro z hz
    have hfun : d = ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ V)),
        (fun _ ↦ (Equiv.Perm.sign σ : ℂ)) *
          ∏ i : Fin (Module.finrank ℂ V),
            fun w ↦ b.repr ((M w) (b i)) (σ i) := by
      ext w
      rw [hdet_eq w, Finset.sum_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Finset.prod_apply]
    rw [hfun]
    refine Finset.analyticAt_sum _ fun σ _ ↦ analyticAt_const.mul ?_
    refine Finset.analyticAt_prod _ fun i _ ↦ ?_
    let ev : (V →L[ℂ] V) →L[ℂ] ℂ :=
      (b.coord (σ i)).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℂ V (b i))
    exact (ev.analyticAt _).comp (hM_an z hz)
  have hd_iff (z : ℂ) (hz : z ∈ Metric.ball μ r) :
      IsUnit (T - z • ContinuousLinearMap.id ℂ X) ↔ d z ≠ 0 := by
    obtain ⟨uz, huz⟩ := hball_u hz
    have hTz : T - z • ContinuousLinearMap.id ℂ X =
        B z * (1 + (Ring.inverse (B z) |>.comp ι).comp P) := by
      have hinvB : B z * Ring.inverse (B z) = 1 := by
        rw [← huz, Ring.mul_inverse_cancel _ uz.isUnit]
      have h1 : T - z • ContinuousLinearMap.id ℂ X = B z + ι.comp P := by
        ext x
        have hAx := DFunLike.congr_fun hAeq x
        simp only [A, B, ← hR_eq, sub_apply, smul_apply, id_apply, add_apply, sub_smul] at hAx ⊢
        have hrearr : T x - z • x = (T x - μ • x) - (z • x - μ • x) := by abel
        rw [hrearr, hAx]; abel
      rw [h1, mul_add, mul_one]
      congr 1
      ext x
      have h2 := DFunLike.congr_fun hinvB (ι (P x))
      simp only [ContinuousLinearMap.mul_def, comp_apply, one_apply_eq_self] at h2 ⊢
      exact h2.symm
    have hmul_unit : IsUnit (B z * (1 + (Ring.inverse (B z) |>.comp ι).comp P)) ↔
        IsUnit (1 + (Ring.inverse (B z) |>.comp ι).comp P) := by
      rw [← huz]
      refine ⟨fun h ↦ ?_, fun h ↦ uz.isUnit.mul h⟩
      have h' := (uz⁻¹).isUnit.mul h
      rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h'
    rw [hTz, hmul_unit, isUnit_one_add_comp_iff]
    change IsUnit (M z) ↔ LinearMap.det (M z).toLinearMap ≠ 0
    rw [isUnit_iff_bijective]
    have hbij_iff : Function.Bijective (M z) ↔ Function.Bijective (M z).toLinearMap := Iff.rfl
    rw [hbij_iff, ← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hnot_acc : ¬ AccPt μ (𝓟 (spec T)) := by
    intro hacc
    rw [accPt_iff_frequently_nhdsNE] at hacc
    have hfreq : ∃ᶠ z in 𝓝[≠] μ, d z = 0 := by
      refine (hacc.and_eventually (nhdsWithin_le_nhds (Metric.ball_mem_nhds μ hr))).mono ?_
      rintro z ⟨hz_spec, hz_ball⟩
      rw [mem_spec_iff] at hz_spec
      by_contra hne
      exact hz_spec ((hd_iff z hz_ball).mpr hne)
    have hzero : EqOn d 0 (Metric.ball μ r) :=
      hd_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball μ r).isPreconnected (Metric.mem_ball_self hr) hfreq
    obtain ⟨z₁, hz₁_ball, hz₁_res⟩ :=
      mem_closure_iff_nhds.mp hclos (Metric.ball μ r) (Metric.ball_mem_nhds μ hr)
    rw [mem_compl_iff, mem_spec_iff, not_not] at hz₁_res
    exact (hd_iff z₁ hz₁_ball).mp hz₁_res (hzero hz₁_ball)
  have hSVEP : T.HasSVEPAt μ := by
    apply ContinuousLinearMap.hasSVEPAt_of_not_accPt_spectrum
    rwa [← spec_eq_spectrum]
  have hasc : HasFiniteAscent A.toLinearMap :=
    hW.isFredholm.hasClosedFiniteCoker.hasFiniteAscent_of_hasSVEPAt hSVEP
  have hnull_lt : A.nullity < ⊤ := by
    rw [nullity_lt_top_iff]; exact hW.isFredholm.finite_ker
  have hdef_eq : A.deficiency = A.nullity := by
    have hf : A.toLinearMap.IsFredholmLinearMap :=
      (LinearMap.isFredholmLinearMap_iff _).mpr
        ⟨(LinearMap.hasFiniteKernel_iff _).mpr hW.isFredholm.finite_ker,
          (LinearMap.hasFiniteCokernel_iff _).mpr hW.isFredholm.finite_coker⟩
    have hidx := hW.index_eq_zero
    rw [index_def] at hidx
    rw [deficiency_def, nullity_def]
    exact (hf.index_eq_zero_iff.mp hidx).symm
  have hdsc : HasFiniteDescent A.toLinearMap :=
    (descent_lt_top_iff _).mp
      ((lemma2_8_iv hdef_eq hnull_lt (Or.inl hasc)).symm ▸ (ascent_lt_top_iff _).mpr hasc)
  exact isBrowder_iff.mpr ⟨hW.isFredholm, hasc, hdsc⟩

/-- The topological boundary of the Browder spectrum $\sigma_b(T)$ is contained in the Kato
spectrum $\sigma_K(T)$ (`main.tex:1046`). -/
theorem frontier_browderSpec_subset_katoSpec (T : X →L[ℂ] X) :
    frontier (browderSpec T) ⊆ katoSpec T := by
  intro μ hμ
  have hmemB : μ ∈ browderSpec T := (isClosed_browderSpec T).closure_eq ▸ hμ.1
  by_contra hnotK
  rw [mem_katoSpec_iff, not_not] at hnotK
  set A := T - μ • ContinuousLinearMap.id ℂ X
  have hnorm (z : ℂ) : ‖(T - z • ContinuousLinearMap.id ℂ X) - A‖ ≤
      ‖z - μ‖ * ‖ContinuousLinearMap.id ℂ X‖ := by
    have hrw : (T - z • ContinuousLinearMap.id ℂ X) - A =
        -(z - μ) • ContinuousLinearMap.id ℂ X :=
      ContinuousLinearMap.ext fun x ↦ by simp [A, sub_smul]
    rw [hrw, norm_smul, norm_neg]
  have hex_idx : ∃ ε > 0, ∀ z ∈ Metric.ball μ ε,
      (T - z • ContinuousLinearMap.id ℂ X).extendedIndex = A.extendedIndex := by
    have hex_of {δ : ℝ} (hδ : 0 < δ)
        (hball : ∀ B : X →L[ℂ] X, ‖B - A‖ < δ → B.extendedIndex = A.extendedIndex) :
        ∃ ε > 0, ∀ z ∈ Metric.ball μ ε,
          (T - z • ContinuousLinearMap.id ℂ X).extendedIndex = A.extendedIndex := by
      refine ⟨δ / (‖ContinuousLinearMap.id ℂ X‖ + 1), div_pos hδ (by positivity), fun z hz ↦ ?_⟩
      have hlt : ‖z - μ‖ * (‖ContinuousLinearMap.id ℂ X‖ + 1) < δ :=
        (lt_div_iff₀ (by positivity)).mp (by simpa [dist_eq_norm] using hz)
      exact hball _ ((hnorm z).trans_lt (by nlinarith [norm_nonneg (z - μ)]))
    rcases hnotK with hu | hc
    · obtain ⟨δ, hδ, hball⟩ := hu.exists_pos_norm_sub_lt
      exact hex_of hδ fun B hB ↦ (hball B hB).2.2
    · obtain ⟨δ, hδ, hball⟩ := hc.exists_pos_norm_sub_lt
      exact hex_of hδ fun B hB ↦ (hball B hB).2.2
  have hclosB : μ ∈ closure (browderSpec T)ᶜ := (frontier_eq_closure_inter_closure.subset hμ).2
  obtain ⟨ε, hε, hidx⟩ := hex_idx
  obtain ⟨ν, hν_ball, hν_B⟩ :=
    mem_closure_iff_nhds.mp hclosB (Metric.ball μ ε) (Metric.ball_mem_nhds μ hε)
  rw [mem_compl_iff, mem_browderSpec_iff, not_not] at hν_B
  have hA_ext : A.extendedIndex = 0 := by
    rw [← hidx ν hν_ball, extendedIndex_of_isFredholm hν_B.isFredholm, hν_B.index_eq_zero]
    simp
  have hA_fred : A.IsFredholm := by
    rw [isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker]
    rcases hnotK with hu | hc
    · refine ⟨hu, .of_cofg_range A ?_⟩
      by_contra hnc
      have hbot := (extendedIndex_eq_bot_iff A).mpr ⟨hu.finite_ker, hnc⟩
      rw [hA_ext] at hbot
      exact EReal.zero_ne_bot hbot
    · refine ⟨.of_isClosed_range_of_finite_ker A hc.isClosed_range ?_, hc⟩
      by_contra hnk
      have htop := (extendedIndex_eq_top_iff A).mpr ⟨hnk, hc.finite_coker⟩
      rw [hA_ext] at htop
      exact EReal.zero_ne_top htop
  have hA_weyl : A.IsWeyl := by
    rw [extendedIndex_of_isFredholm hA_fred] at hA_ext
    exact isWeyl_iff.mpr ⟨hA_fred, by exact_mod_cast hA_ext⟩
  have hclos_spec : μ ∈ closure (spec T)ᶜ := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨ξ, hξ_ball, hξ_B⟩ :=
      mem_closure_iff_nhds.mp hclosB (Metric.ball μ δ) (Metric.ball_mem_nhds μ hδ)
    have hξ_notD : ξ ∉ drazinSpec T := fun hD ↦ hξ_B (drazinSpec_subset_browderSpec T hD)
    obtain ⟨r, hr, hball_u⟩ := exists_punctured_ball_disjoint_spec_of_notMem_drazinSpec hξ_notD
    have hdist_lt : dist ξ μ < δ := Metric.mem_ball.mp hξ_ball
    set t : ℝ := min (r / 2) ((δ - dist ξ μ) / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos (sub_pos.mpr hdist_lt))
    refine ⟨ξ + (t : ℂ), hδU ?_, ?_⟩
    · rw [Metric.mem_ball]
      calc dist (ξ + (t : ℂ)) μ ≤ dist (ξ + (t : ℂ)) ξ + dist ξ μ := dist_triangle _ _ _
        _ = ‖(t : ℂ)‖ + dist ξ μ := by simp [dist_eq_norm]
        _ = t + dist ξ μ := by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        _ ≤ (δ - dist ξ μ) / 2 + dist ξ μ := by linarith [min_le_right (r / 2) ((δ - dist ξ μ) / 2)]
        _ < δ := by linarith
    · rw [mem_compl_iff, mem_spec_iff, not_not]
      refine hball_u (ξ + (t : ℂ)) ?_ ?_
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      · intro heq
        have ht0 : (t : ℂ) = 0 := by simpa using congrArg (fun z ↦ z - ξ) heq
        exact ht_pos.ne' (Complex.ofReal_eq_zero.mp ht0)
  exact (mem_browderSpec_iff.mp hmemB)
    (isBrowder_of_isWeyl_of_mem_closure_compl_spec hA_weyl hclos_spec)

/-- The topological boundary of the Drazin spectrum $\sigma_D(T)$ is contained in the descent
spectrum $\sigma_{des}(T)$ (`main.tex:1054-1063`). -/
theorem frontier_drazinSpec_subset_descentSpec (T : X →L[ℂ] X) :
    frontier (drazinSpec T) ⊆ descentSpec T := by
  intro μ hμ
  have hmemD : μ ∈ drazinSpec T := (isClosed_drazinSpec T).closure_eq ▸ hμ.1
  have hclosD : μ ∈ closure (drazinSpec T)ᶜ := (frontier_eq_closure_inter_closure.subset hμ).2
  by_contra hnot_des
  rw [mem_descentSpec_iff, not_not] at hnot_des
  have heig : ∀ U ∈ 𝓝 μ, ∃ ξ ∈ U, ¬ HasEigenvalue T.toLinearMap ξ := by
    intro U hU
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨ν, hν_ball, hν_notD⟩ :=
      mem_closure_iff_nhds.mp hclosD (Metric.ball μ δ) (Metric.ball_mem_nhds μ hδ)
    obtain ⟨r, hr, hball_u⟩ := exists_punctured_ball_disjoint_spec_of_notMem_drazinSpec hν_notD
    have hdist_lt : dist ν μ < δ := Metric.mem_ball.mp hν_ball
    set t : ℝ := min (r / 2) ((δ - dist ν μ) / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos (sub_pos.mpr hdist_lt))
    refine ⟨ν + (t : ℂ), hδU ?_, ?_⟩
    · rw [Metric.mem_ball]
      calc dist (ν + (t : ℂ)) μ ≤ dist (ν + (t : ℂ)) ν + dist ν μ := dist_triangle _ _ _
        _ = ‖(t : ℂ)‖ + dist ν μ := by simp [dist_eq_norm]
        _ = t + dist ν μ := by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        _ ≤ (δ - dist ν μ) / 2 + dist ν μ := by linarith [min_le_right (r / 2) ((δ - dist ν μ) / 2)]
        _ < δ := by linarith
    · have hu : IsUnit (T - (ν + (t : ℂ)) • ContinuousLinearMap.id ℂ X) := by
        refine hball_u (ν + (t : ℂ)) ?_ ?_
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg ht_pos.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hr)
        · intro heq
          have ht0 : (t : ℂ) = 0 := by simpa using congrArg (fun z ↦ z - ν) heq
          exact ht_pos.ne' (Complex.ofReal_eq_zero.mp ht0)
      intro hev
      obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hev
      rw [mem_eigenspace_iff] at hx_mem
      have h0 : (T - (ν + (t : ℂ)) • ContinuousLinearMap.id ℂ X) x = 0 := by
        change T.toLinearMap x - (ν + (t : ℂ)) • x = 0
        rw [hx_mem, sub_self]
      exact hx_ne ((isUnit_iff_bijective.mp hu).1 (h0.trans (map_zero _).symm))
  exact (mem_drazinSpec_iff.mp hmemD) (lemma2_10_sub heig hnot_des)

omit [CompleteSpace X] in
private lemma precomp_pow_eq (A : X →L[ℂ] X) (k : ℕ) :
    (precomp ℂ (A ^ k) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    ext ψ x; rfl
  | succ k ih =>
    rw [pow_succ', pow_succ, ← ih]
    ext ψ x
    change ψ ((A * A ^ k) x) = ((precomp ℂ (A ^ k)) ((precomp ℂ A) ψ)) x
    rfl

omit [CompleteSpace X] in
private lemma range_precomp_pow_le_orthogonalBilin_ker (A : X →L[ℂ] X) (k : ℕ) :
    LinearMap.range ((precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap ^ k) ≤
      (LinearMap.ker (A.toLinearMap ^ k)).orthogonalBilin (topDualPairing ℂ X).flip := by
  rintro _ ⟨ψ, rfl⟩ x hx
  rw [LinearMap.mem_ker, ← toLinearMap_pow] at hx
  rw [← toLinearMap_pow, ← precomp_pow_eq]
  change ψ ((A ^ k) x) = 0
  have hx' : (A ^ k) x = 0 := hx
  rw [hx', map_zero]

/-- On a complex Banach space, $A$ is left Drazin invertible if and only if its Banach transpose
$A^*$ is right Drazin invertible. -/
theorem isLeftDrazin_iff_isRightDrazin_precomp (A : X →L[ℂ] X) :
    IsLeftDrazin A ↔ IsRightDrazin (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  set S : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ A
  rw [isLeftDrazin_iff, isRightDrazin_iff]
  constructor
  · rintro ⟨hasc, hcl⟩
    set a : ℕ := (ascent A.toLinearMap).toNat
    have ha_eq : ascent A.toLinearMap = a :=
      (ENat.natCast_toNat ((ascent_lt_top_iff _).mpr hasc).ne).symm
    have ha_at : HasAscentAt A.toLinearMap a := ((ascent_eq_natCast_iff _ _).mp ha_eq).1
    have hker_eq : LinearMap.ker (A.toLinearMap ^ (a + 1)) = LinearMap.ker (A.toLinearMap ^ a) :=
      ((hasAscentAt_iff _ _).mp ha_at).symm
    have hcl_pow : IsClosed ((A ^ (a + 1)).range : Set X) := by
      simpa [toLinearMap_pow] using hcl
    have hS_ran_a1 : LinearMap.range (S.toLinearMap ^ (a + 1)) =
        (LinearMap.ker (A.toLinearMap ^ (a + 1))).orthogonalBilin (topDualPairing ℂ X).flip := by
      rw [← toLinearMap_pow, ← precomp_pow_eq]
      simpa [toLinearMap_pow] using (A ^ (a + 1)).range_precomp_eq_orthogonalBilin_ker hcl_pow
    have hS_eq :
        LinearMap.range (S.toLinearMap ^ a) = LinearMap.range (S.toLinearMap ^ (a + 1)) := by
      refine le_antisymm ?_ (LinearMap.range_pow_succ_le S.toLinearMap a)
      calc LinearMap.range (S.toLinearMap ^ a)
          ≤ (LinearMap.ker (A.toLinearMap ^ a)).orthogonalBilin (topDualPairing ℂ X).flip :=
            range_precomp_pow_le_orthogonalBilin_ker A a
        _ = (LinearMap.ker (A.toLinearMap ^ (a + 1))).orthogonalBilin
              (topDualPairing ℂ X).flip := by
            rw [hker_eq]
        _ = LinearMap.range (S.toLinearMap ^ (a + 1)) := hS_ran_a1.symm
    have hdsc : HasFiniteDescent S.toLinearMap := ⟨a, hS_eq⟩
    set d : ℕ := (descent S.toLinearMap).toNat
    have hd_eq : descent S.toLinearMap = d :=
      (ENat.natCast_toNat ((descent_lt_top_iff _).mpr hdsc).ne).symm
    have hd_at : HasDescentAt S.toLinearMap d := ((descent_eq_natCast_iff _ _).mp hd_eq).1
    have hd_le_a : d ≤ a := by
      have h1 : descent S.toLinearMap ≤ a :=
        (descent_le_natCast_iff _ _).mpr ((hasDescentAt_iff _ _).mpr hS_eq)
      rw [hd_eq] at h1; exact Nat.cast_le.mp h1
    have hran_d_eq :
        LinearMap.range (S.toLinearMap ^ d) = LinearMap.range (S.toLinearMap ^ (a + 1)) :=
      (hd_at.range_pow_eq_of_le (hd_le_a.trans (Nat.le_succ a))).symm
    refine ⟨hdsc, ?_⟩
    rw [hran_d_eq, ← toLinearMap_pow, ← precomp_pow_eq]
    exact (isClosed_range_precomp_iff (A ^ (a + 1))).mpr hcl_pow
  · rintro ⟨hdsc, hclS⟩
    set d : ℕ := (descent S.toLinearMap).toNat
    have hd_eq : descent S.toLinearMap = d :=
      (ENat.natCast_toNat ((descent_lt_top_iff _).mpr hdsc).ne).symm
    have hd_at : HasDescentAt S.toLinearMap d := ((descent_eq_natCast_iff _ _).mp hd_eq).1
    have hS_eq : LinearMap.range (S.toLinearMap ^ d) = LinearMap.range (S.toLinearMap ^ (d + 1)) :=
      (hasDescentAt_iff _ _).mp hd_at
    have hker_d : LinearMap.ker (A.toLinearMap ^ d) = LinearMap.ker (A.toLinearMap ^ (d + 1)) := by
      have h1 : (A ^ d).ker =
          (precomp ℂ (A ^ d) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).range.orthogonalBilin
            (topDualPairing ℂ X) := (A ^ d).ker_eq_orthogonalBilin_range_precomp
      have h2 : (A ^ (d + 1)).ker =
          (precomp ℂ (A ^ (d + 1)) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).range.orthogonalBilin
            (topDualPairing ℂ X) := (A ^ (d + 1)).ker_eq_orthogonalBilin_range_precomp
      rw [← toLinearMap_pow, ← toLinearMap_pow]
      change (A ^ d).ker = (A ^ (d + 1)).ker
      rw [h1, h2, precomp_pow_eq, precomp_pow_eq]
      change (LinearMap.range (S ^ d).toLinearMap).orthogonalBilin (topDualPairing ℂ X) =
        (LinearMap.range (S ^ (d + 1)).toLinearMap).orthogonalBilin (topDualPairing ℂ X)
      rw [toLinearMap_pow, toLinearMap_pow, hS_eq]
    have hasc : HasFiniteAscent A.toLinearMap := ⟨d, hker_d⟩
    set a : ℕ := (ascent A.toLinearMap).toNat
    have ha_eq : ascent A.toLinearMap = a :=
      (ENat.natCast_toNat ((ascent_lt_top_iff _).mpr hasc).ne).symm
    have ha_at : HasAscentAt A.toLinearMap a := ((ascent_eq_natCast_iff _ _).mp ha_eq).1
    have ha_le_d : a ≤ d := by
      have h1 : ascent A.toLinearMap ≤ d :=
        (ascent_le_natCast_iff _ _).mpr ((hasAscentAt_iff _ _).mpr hker_d)
      rw [ha_eq] at h1; exact Nat.cast_le.mp h1
    have hker_a_eq_d : LinearMap.ker (A.toLinearMap ^ a) = LinearMap.ker (A.toLinearMap ^ d) :=
      (ha_at.ker_pow_eq_of_le ha_le_d).symm
    have hclS_pow : IsClosed ((precomp ℂ (A ^ d) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).range :
        Set (StrongDual ℂ X)) := by
      rw [precomp_pow_eq]; simpa [toLinearMap_pow] using hclS
    have hclA_d : IsClosed ((A ^ d).range : Set X) :=
      (isClosed_range_precomp_iff (A ^ d)).mp hclS_pow
    have hS_ran_d : LinearMap.range (S.toLinearMap ^ d) =
        (LinearMap.ker (A.toLinearMap ^ d)).orthogonalBilin (topDualPairing ℂ X).flip := by
      rw [← toLinearMap_pow, ← precomp_pow_eq]
      simpa [toLinearMap_pow] using (A ^ d).range_precomp_eq_orthogonalBilin_ker hclA_d
    have hS_ran_a_eq_d :
        LinearMap.range (S.toLinearMap ^ a) = LinearMap.range (S.toLinearMap ^ d) := by
      refine le_antisymm ?_ (LinearMap.range_pow_antitone S.toLinearMap ha_le_d)
      calc LinearMap.range (S.toLinearMap ^ a)
          ≤ (LinearMap.ker (A.toLinearMap ^ a)).orthogonalBilin (topDualPairing ℂ X).flip :=
            range_precomp_pow_le_orthogonalBilin_ker A a
        _ = (LinearMap.ker (A.toLinearMap ^ d)).orthogonalBilin (topDualPairing ℂ X).flip := by
            rw [hker_a_eq_d]
        _ = LinearMap.range (S.toLinearMap ^ d) := hS_ran_d.symm
    have hS_ran_a1_eq_d :
        LinearMap.range (S.toLinearMap ^ (a + 1)) = LinearMap.range (S.toLinearMap ^ d) := by
      refine le_antisymm ?_ ?_
      · exact (LinearMap.range_pow_succ_le S.toLinearMap a).trans hS_ran_a_eq_d.le
      · rw [hS_eq]
        exact LinearMap.range_pow_antitone S.toLinearMap (Nat.add_le_add_right ha_le_d 1)
    refine ⟨hasc, ?_⟩
    have hclS_a1 : IsClosed ((precomp ℂ (A ^ (a + 1)) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).range :
        Set (StrongDual ℂ X)) := by
      rw [precomp_pow_eq]
      have hsub : (S ^ (a + 1)).range = LinearMap.range (S.toLinearMap ^ d) := by
        rw [toLinearMap_pow, hS_ran_a1_eq_d]
      rw [hsub]
      exact hclS
    have hclA_a1 := (isClosed_range_precomp_iff (A ^ (a + 1))).mp hclS_a1
    simpa [toLinearMap_pow] using hclA_a1

/-- Duality between left and right Drazin spectra under Banach transpose
(`main.tex:1066-1068`). -/
theorem leftDrazinSpec_eq_rightDrazinSpec_precomp (T : X →L[ℂ] X) :
    leftDrazinSpec T = rightDrazinSpec (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  ext μ
  rw [mem_leftDrazinSpec_iff, mem_rightDrazinSpec_iff, ← precomp_sub_smul_id,
    isLeftDrazin_iff_isRightDrazin_precomp]

end BoundaryAndDuality

/-! ### 4. Proposition 4.2 (`main.tex:1010-1071`) -/

section Proposition4_2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma lrSpec_subset_spec (T : X →L[ℂ] X) : lrSpec T ⊆ spec T := by
  rw [lrSpec_eq_inter]; exact Set.inter_subset_left.trans (leftSpec_subset_spec T)

omit [CompleteSpace X] in
private lemma approxPointSpec_inter_defectSpec_subset_lrSpec (T : X →L[ℂ] X) :
    approxPointSpec T ∩ defectSpec T ⊆ lrSpec T := by
  rw [lrSpec_eq_inter]
  exact Set.inter_subset_inter (approxPointSpec_subset_leftSpec T) (defectSpec_subset_rightSpec T)

private lemma sf0Spec_subset_spec (T : X →L[ℂ] X) : sf0Spec T ⊆ spec T := by
  intro μ hμ
  rw [mem_sf0Spec_iff] at hμ
  rw [mem_spec_iff]
  intro hu
  apply hμ
  rw [isSF0_iff]
  have hbij := isUnit_iff_bijective.mp hu
  exact ⟨Or.inl hu.isBrowder.isFredholm.isUpperSemiFredholm,
    Or.inl (LinearMap.ker_eq_bot.mpr hbij.1)⟩

omit [CompleteSpace X] in
private lemma approxPointSpec_inter_defectSpec_subset_sf0Spec (T : X →L[ℂ] X) :
    approxPointSpec T ∩ defectSpec T ⊆ sf0Spec T := by
  rintro μ ⟨ha, hsu⟩
  rw [mem_approxPointSpec_iff, isBoundedBelowOp_iff] at ha
  rw [mem_defectSpec_iff] at hsu
  rw [mem_sf0Spec_iff, isSF0_iff]
  rintro ⟨hsf, hkd⟩
  have hcl : IsClosed ((T - μ • ContinuousLinearMap.id ℂ X).range : Set X) :=
    hsf.elim (fun hu ↦ hu.isClosed_range) (fun hc ↦ hc.isClosed_range)
  rcases hkd with hker | hran
  · exact ha ⟨LinearMap.ker_eq_bot.mp hker, hcl⟩
  · exact hsu (LinearMap.range_eq_top.mp hran)

private lemma semiRegularSpec_subset_spec (T : X →L[ℂ] X) : semiRegularSpec T ⊆ spec T := by
  intro μ hμ
  rw [mem_semiRegularSpec_iff] at hμ
  rw [mem_spec_iff]
  intro hu
  apply hμ
  rw [isSemiRegular_iff]
  have hbij := isUnit_iff_bijective.mp hu
  refine ⟨by rw [LinearMap.range_eq_top.mpr hbij.2]; exact isClosed_univ, ?_⟩
  rw [LinearMap.ker_eq_bot.mpr hbij.1]
  exact bot_le

omit [CompleteSpace X] in
private lemma descentSpec_subset_rightDrazinSpec (T : X →L[ℂ] X) :
    descentSpec T ⊆ rightDrazinSpec T := by
  intro μ h
  rw [mem_descentSpec_iff] at h
  rw [mem_rightDrazinSpec_iff, isRightDrazin_iff]
  exact fun hR ↦ h hR.1

private lemma rightDrazinSpec_subset_drazinSpec (T : X →L[ℂ] X) :
    rightDrazinSpec T ⊆ drazinSpec T := by
  intro μ hμ
  rw [mem_rightDrazinSpec_iff, isRightDrazin_iff] at hμ
  rw [mem_drazinSpec_iff]
  intro hD
  apply hμ
  have hdsc : HasFiniteDescent (T - μ • ContinuousLinearMap.id ℂ X).toLinearMap :=
    (ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hD).2
  set A := T - μ • ContinuousLinearMap.id ℂ X
  set d : ℕ := (descent A.toLinearMap).toNat
  have hd_eq : descent A.toLinearMap = d :=
    (ENat.natCast_toNat ((descent_lt_top_iff _).mpr hdsc).ne).symm
  have hd_at : HasDescentAt A.toLinearMap d := ((descent_eq_natCast_iff _ _).mp hd_eq).1
  obtain ⟨M, N, hMN, hM, hN, hUnitM, hNilpN⟩ :=
    ContinuousLinearMap.isDrazinInvertible_iff_exists_isTopCompl_isUnit_isNilpotent.mp hD
  obtain ⟨k, hk⟩ := hNilpN
  have hran_eq_M : LinearMap.range (A.toLinearMap ^ max d k) = M := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨x, rfl⟩
      have hdecomp : x ∈ M ⊔ N := hMN.isCompl.sup_eq_top.symm ▸ trivial
      obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.mp hdecomp
      rw [map_add]
      have hm_pow : (A.toLinearMap ^ max d k) m ∈ M := by
        have hstep : ∀ j : ℕ, (A.toLinearMap ^ j) m ∈ M := by
          intro j
          induction j with
          | zero => simpa using hm
          | succ j ih => rw [pow_succ', mul_apply_eq_comp]; exact hM _ ih
        exact hstep (max d k)
      have hn_zero : (A.toLinearMap ^ max d k) n = 0 := by
        have hpow_eq : ∀ j : ℕ, (A.toLinearMap ^ j) n = (((A.restrict hN) ^ j) ⟨n, hn⟩ : X) := by
          intro j
          induction j with
          | zero => rfl
          | succ j ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', ContinuousLinearMap.mul_def,
              comp_apply]
            rfl
        rw [hpow_eq]
        have hpow_nil : (A.restrict hN) ^ max d k = 0 := by
          rw [← Nat.add_sub_of_le (le_max_right d k), pow_add, hk, zero_mul]
        rw [hpow_nil]; rfl
      rw [hn_zero, add_zero]
      exact hm_pow
    · intro m hm
      obtain ⟨u, hu⟩ := hUnitM.pow (max d k)
      let v : M := (↑u⁻¹ : M →L[ℂ] M) ⟨m, hm⟩
      have hv : ((A.restrict hM) ^ max d k) v = ⟨m, hm⟩ := by
        rw [← hu]
        exact congrArg (fun f : M →L[ℂ] M ↦ f ⟨m, hm⟩) u.mul_inv
      refine ⟨v.1, ?_⟩
      have hpow_eq : ∀ j : ℕ, (A.toLinearMap ^ j) v.1 = (((A.restrict hM) ^ j) v : X) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', ContinuousLinearMap.mul_def,
            comp_apply]
          rfl
      rw [hpow_eq, hv]
  have hran_d : LinearMap.range (A.toLinearMap ^ d) = M := by
    rw [← hd_at.range_pow_eq_of_le (le_max_left d k), hran_eq_M]
  exact ⟨hdsc, hran_d ▸ (Submodule.isTopCompl_iff_isCompl_isClosed.mp hMN).2.1⟩

/-- **Proposition 4.2(i)** (`main.tex:1015-1017`): for $\sigma_* \in \{\sigma_{lr}, \sigma_{SF_0},
\sigma_{su}, \sigma_r, \sigma_a, \sigma_l, \sigma_{se}\}$, $\eta(\sigma_*(T)) = \eta(\sigma(T))$. -/
theorem proposition4_2_i (T : X →L[ℂ] X) :
    Complex.polynomialHull (lrSpec T) = Complex.polynomialHull (spec T) ∧
      Complex.polynomialHull (sf0Spec T) = Complex.polynomialHull (spec T) ∧
      Complex.polynomialHull (defectSpec T) = Complex.polynomialHull (spec T) ∧
      Complex.polynomialHull (rightSpec T) = Complex.polynomialHull (spec T) ∧
      Complex.polynomialHull (approxPointSpec T) = Complex.polynomialHull (spec T) ∧
      Complex.polynomialHull (leftSpec T) = Complex.polynomialHull (spec T) ∧
      Complex.polynomialHull (semiRegularSpec T) = Complex.polynomialHull (spec T) := by
  have hK := isCompact_spec T
  have hfr := frontier_spec_subset_approxPointSpec_inter_defectSpec T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact polynomialHull_eq_of_frontier_subset hK (lrSpec_subset_spec T)
      (hfr.trans (approxPointSpec_inter_defectSpec_subset_lrSpec T))
  · exact polynomialHull_eq_of_frontier_subset hK (sf0Spec_subset_spec T)
      (hfr.trans (approxPointSpec_inter_defectSpec_subset_sf0Spec T))
  · exact polynomialHull_eq_of_frontier_subset hK
      ((defectSpec_subset_rightSpec T).trans (rightSpec_subset_spec T))
      (hfr.trans Set.inter_subset_right)
  · exact polynomialHull_eq_of_frontier_subset hK (rightSpec_subset_spec T)
      (hfr.trans (approxPointSpec_inter_defectSpec_subset_rightSpec T))
  · exact polynomialHull_eq_of_frontier_subset hK
      ((approxPointSpec_subset_leftSpec T).trans (leftSpec_subset_spec T))
      (hfr.trans Set.inter_subset_left)
  · exact polynomialHull_eq_of_frontier_subset hK (leftSpec_subset_spec T)
      (hfr.trans (approxPointSpec_inter_defectSpec_subset_leftSpec T))
  · exact polynomialHull_eq_of_frontier_subset hK (semiRegularSpec_subset_spec T)
      (frontier_spec_subset_semiRegularSpec T)

/-- **Proposition 4.2(ii)** (`main.tex:1021-1024`): for all 16 semi-Browder, semi-Weyl,
semi-Fredholm, essential, and Kato spectra between $\sigma_K(T)$ and $\sigma_b(T)$,
$\eta(\sigma_*(T)) = \eta(\sigma_b(T))$. -/
theorem proposition4_2_ii (T : X →L[ℂ] X) :
    Complex.polynomialHull (upperSemiBrowderSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (leftSemiBrowderSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (lowerSemiBrowderSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (rightSemiBrowderSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (upperSemiWeylSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (leftSemiWeylSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (lowerSemiWeylSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (rightSemiWeylSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (weylSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (upperSemiFredholmSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (lowerSemiFredholmSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (leftSemiFredholmSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (rightSemiFredholmSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (essentialSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (katoSpec T) = Complex.polynomialHull (browderSpec T) ∧
      Complex.polynomialHull (thirdKatoSpec T) = Complex.polynomialHull (browderSpec T) := by
  have hK := isCompact_browderSpec T
  have hfr := frontier_browderSpec_subset_katoSpec T
  have h1 := katoSpec_subset_upperSemiFredholmSpec T
  have h2 := upperSemiFredholmSpec_subset_upperSemiWeylSpec T
  have h3 := upperSemiWeylSpec_subset_upperSemiBrowderSpec T
  have h4 := upperSemiBrowderSpec_subset_browderSpec T
  have g1 := katoSpec_subset_lowerSemiFredholmSpec T
  have g2 := lowerSemiFredholmSpec_subset_lowerSemiWeylSpec T
  have g3 := lowerSemiWeylSpec_subset_lowerSemiBrowderSpec T
  have g4 := lowerSemiBrowderSpec_subset_browderSpec T
  have k0 := katoSpec_subset_thirdKatoSpec T
  have l1 := thirdKatoSpec_subset_leftSemiFredholmSpec T
  have l2 := leftSemiFredholmSpec_subset_leftSemiWeylSpec T
  have l3 := leftSemiWeylSpec_subset_leftSemiBrowderSpec T
  have l4 := leftSemiBrowderSpec_subset_browderSpec T
  have r1 := thirdKatoSpec_subset_rightSemiFredholmSpec T
  have r2 := rightSemiFredholmSpec_subset_rightSemiWeylSpec T
  have r3 := rightSemiWeylSpec_subset_rightSemiBrowderSpec T
  have r4 := rightSemiBrowderSpec_subset_browderSpec T
  have e1 := katoSpec_subset_essentialSpec T
  have e2 := essentialSpec_subset_weylSpec T
  have e3 := weylSpec_subset_browderSpec T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact polynomialHull_eq_of_frontier_subset hK h4 (hfr.trans (h1.trans (h2.trans h3)))
  · exact polynomialHull_eq_of_frontier_subset hK l4
      (hfr.trans (k0.trans (l1.trans (l2.trans l3))))
  · exact polynomialHull_eq_of_frontier_subset hK g4 (hfr.trans (g1.trans (g2.trans g3)))
  · exact polynomialHull_eq_of_frontier_subset hK r4
      (hfr.trans (k0.trans (r1.trans (r2.trans r3))))
  · exact polynomialHull_eq_of_frontier_subset hK (h3.trans h4) (hfr.trans (h1.trans h2))
  · exact polynomialHull_eq_of_frontier_subset hK (l3.trans l4)
      (hfr.trans (k0.trans (l1.trans l2)))
  · exact polynomialHull_eq_of_frontier_subset hK (g3.trans g4) (hfr.trans (g1.trans g2))
  · exact polynomialHull_eq_of_frontier_subset hK (r3.trans r4)
      (hfr.trans (k0.trans (r1.trans r2)))
  · exact polynomialHull_eq_of_frontier_subset hK e3 (hfr.trans (e1.trans e2))
  · exact polynomialHull_eq_of_frontier_subset hK (h2.trans (h3.trans h4)) (hfr.trans h1)
  · exact polynomialHull_eq_of_frontier_subset hK (g2.trans (g3.trans g4)) (hfr.trans g1)
  · exact polynomialHull_eq_of_frontier_subset hK (l2.trans (l3.trans l4))
      (hfr.trans (k0.trans l1))
  · exact polynomialHull_eq_of_frontier_subset hK (r2.trans (r3.trans r4))
      (hfr.trans (k0.trans r1))
  · exact polynomialHull_eq_of_frontier_subset hK (e2.trans e3) (hfr.trans e1)
  · exact polynomialHull_eq_of_frontier_subset hK (e1.trans (e2.trans e3)) hfr
  · exact polynomialHull_eq_of_frontier_subset hK (l1.trans (l2.trans (l3.trans l4)))
      (hfr.trans k0)

/-- **Proposition 4.2(iii)** (`main.tex:1028-1029`):
$\eta(\sigma_D(T)) = \eta(\sigma_{des}(T)) = \eta(\sigma_{rD}(T)) = \eta(\sigma_{lD}(T))$. -/
theorem proposition4_2_iii (T : X →L[ℂ] X) :
    Complex.polynomialHull (drazinSpec T) = Complex.polynomialHull (descentSpec T) ∧
      Complex.polynomialHull (drazinSpec T) = Complex.polynomialHull (rightDrazinSpec T) ∧
      Complex.polynomialHull (drazinSpec T) = Complex.polynomialHull (leftDrazinSpec T) := by
  have hK := isCompact_drazinSpec T
  have hfr := frontier_drazinSpec_subset_descentSpec T
  have hdes : Complex.polynomialHull (descentSpec T) = Complex.polynomialHull (drazinSpec T) :=
    polynomialHull_eq_of_frontier_subset hK
      ((descentSpec_subset_rightDrazinSpec T).trans (rightDrazinSpec_subset_drazinSpec T)) hfr
  have hrD : Complex.polynomialHull (rightDrazinSpec T) = Complex.polynomialHull (drazinSpec T) :=
    polynomialHull_eq_of_frontier_subset hK (rightDrazinSpec_subset_drazinSpec T)
      (hfr.trans (descentSpec_subset_rightDrazinSpec T))
  have hlD : Complex.polynomialHull (leftDrazinSpec T) = Complex.polynomialHull (drazinSpec T) := by
    let S : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ T
    have hK' := isCompact_drazinSpec S
    have hfr' := frontier_drazinSpec_subset_descentSpec S
    have hrD' : Complex.polynomialHull (rightDrazinSpec S) =
        Complex.polynomialHull (drazinSpec S) :=
      polynomialHull_eq_of_frontier_subset hK' (rightDrazinSpec_subset_drazinSpec S)
        (hfr'.trans (descentSpec_subset_rightDrazinSpec S))
    rw [leftDrazinSpec_eq_rightDrazinSpec_precomp T, hrD', drazinSpec_precomp T]
  exact ⟨hdes.symm, hrD.symm, hlD.symm⟩

end Proposition4_2

end

end Papers.arxiv_0906_5055
