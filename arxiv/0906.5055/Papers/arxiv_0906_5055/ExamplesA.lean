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

public import Papers.arxiv_0906_5055.Defs
public import Papers.arxiv_0906_5055.ExamplesHelpers
public import Papers.arxiv_0906_5055.PolynomialHullAndHoles

import PaperLib.Analysis.GeneralizedFrame.Shift
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Papers.arxiv_0906_5055.DrazinAscentDescent
import Papers.arxiv_0906_5055.SVEPAndPoles
import Papers.arxiv_0906_5055.SemiFredholmBlocks

/-!
# Counterexamples and Sharpness Results (Section 5, Examples 5.1–5.3 & Intro Eq. (9))

Concrete Hilbert-space counterexamples on $\ell^2(\mathbb{N}, \mathbb{C})$ and
$\ell^2(\mathbb{N} \times \mathbb{N}, \mathbb{C})$ demonstrating the sharpness of the spectral
decompositions for $2 \times 2$ upper-triangular operator matrices, together with a counterexample
to the introduction's equation (9) erratum, formalized under standard Lean axioms.

## Source correspondence (`main.tex` §1, §5)

* Example 5.1 (`main.tex:1232-1276`): failure of equation (1) and the filling-in-hole property for
  all 16 left/upper and right/lower spectra (`example5_1_left`, `example5_1_right`).
* Intro Eq. (9) erratum (`main.tex:336-338`): counterexample showing that equation (9) fails at
  $\lambda = 0$ for $\sigma_K, \sigma_{K_3}, \sigma_{SF0}, \sigma_{lr}$
  (`intro_eq9_erratum_counterexample`).
* Example 5.2 (`main.tex:1283-1296`): failure of equations (1)–(9) for the ascent spectrum
  $\sigma_{asc}$ (`example5_2`).
* Example 5.3 (`main.tex:1314-1322`): disproof of equation (13) for $\sigma_{ab}$ (`example5_3`).
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Submodule Module.End Filter
open scoped Topology ENNReal InnerProductSpace InnerProduct ComplexOrder

public noncomputable section

/-! ### 1. Example 5.1 (`main.tex:1232-1276`) and Intro Eq. (9) Erratum (`main.tex:336-338`) -/

/-- The upper-left block $A = \bigoplus_{j=1}^\infty V$ of Example 5.1 on `L2Prod`. -/
def ex5_1_A : L2Prod →L[ℂ] L2Prod := ContinuousLinearMap.lpDoubleShift

/-- The lower-right block $B = 0$ of Example 5.1 on `L2`. -/
def ex5_1_B : L2 →L[ℂ] L2 := 0

/-- The upper-right corner $C : \ell^2 \to \ell^2(\mathbb{N} \times \mathbb{N})$ of Example 5.1:
$(Cy)(j, 0) = y_j$ and $(Cy)(j, k+1) = 0$. -/
def ex5_1_C : L2 →L[ℂ] L2Prod :=
  lpInject (fun j : ℕ ↦ (j, 0)) (fun _ _ h ↦ (Prod.mk.inj h).1)

@[simp] theorem ex5_1_C_apply_zero (y : L2) (j : ℕ) : ex5_1_C y (j, 0) = y j :=
  lpInject_apply_image (fun i : ℕ ↦ (i, 0)) (fun _ _ h ↦ (Prod.mk.inj h).1) y j

@[simp] theorem ex5_1_C_apply_succ (y : L2) (j k : ℕ) : ex5_1_C y (j, k + 1) = 0 :=
  lpInject_apply_not_mem (fun i : ℕ ↦ (i, 0)) (fun _ _ h ↦ (Prod.mk.inj h).1) y
    (fun _ h ↦ Nat.succ_ne_zero k (Prod.mk.inj h).2.symm)

theorem norm_ex5_1_C (y : L2) : ‖ex5_1_C y‖ = ‖y‖ :=
  norm_lpInject (fun i : ℕ ↦ (i, 0)) (fun _ _ h ↦ (Prod.mk.inj h).1) y

/-- The $2 \times 2$ block operator $M_C$ of Example 5.1. -/
def ex5_1_M : (L2Prod × L2) →L[ℂ] (L2Prod × L2) :=
  upperTriangularBlock ex5_1_A ex5_1_B ex5_1_C

private def ex5_1_M_hilbert : WithLp 2 (L2Prod × L2) →L[ℂ] WithLp 2 (L2Prod × L2) :=
  (prodWithLp2Equiv L2Prod L2).symm.conjContinuousAlgEquiv ex5_1_M

private theorem ex5_1_M_hilbert_apply (p : WithLp 2 (L2Prod × L2)) :
    ex5_1_M_hilbert p =
      WithLp.toLp 2 (ex5_1_A (WithLp.ofLp p).1 + ex5_1_C (WithLp.ofLp p).2, (0 : L2)) := by
  change (prodWithLp2Equiv L2Prod L2).symm (ex5_1_M (prodWithLp2Equiv L2Prod L2 p)) = _
  rw [prodWithLp2Equiv_apply, ex5_1_M, upperTriangularBlock_apply, ex5_1_B, zero_apply,
    prodWithLp2Equiv_symm_apply]

private theorem norm_ex5_1_M_hilbert (p : WithLp 2 (L2Prod × L2)) :
    ‖ex5_1_M_hilbert p‖ = ‖p‖ := by
  have horth : ⟪ex5_1_A (WithLp.ofLp p).1, ex5_1_C (WithLp.ofLp p).2⟫_ℂ = 0 := by
    rw [lp.inner_eq_tsum]
    have hzero : (fun i : ℕ × ℕ ↦
        ⟪ex5_1_A (WithLp.ofLp p).1 i, ex5_1_C (WithLp.ofLp p).2 i⟫_ℂ) = 0 := by
      funext ⟨j, k⟩
      rw [Pi.zero_apply]
      cases k with
      | zero => simp [ex5_1_A, ContinuousLinearMap.lpDoubleShift_apply_zero]
      | succ k => simp [ex5_1_C_apply_succ]
    rw [hzero]
    exact tsum_zero
  have hsq : ‖ex5_1_M_hilbert p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [ex5_1_M_hilbert_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖ex5_1_A (WithLp.ofLp p).1 + ex5_1_C (WithLp.ofLp p).2‖ ^ 2 + ‖(0 : L2)‖ ^ 2 =
      ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    simp_rw [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      norm_ex5_1_C, ex5_1_A, ContinuousLinearMap.norm_lpDoubleShift_apply]
  nlinarith [norm_nonneg (ex5_1_M_hilbert p), norm_nonneg p]

private theorem not_cofg_ex5_1_M_hilbert : ¬ ex5_1_M_hilbert.range.CoFG := by
  let Q : WithLp 2 (L2Prod × L2) →L[ℂ] L2 :=
    (ContinuousLinearMap.snd ℂ L2Prod L2).comp
      (prodWithLp2Equiv L2Prod L2 : WithLp 2 (L2Prod × L2) →L[ℂ] L2Prod × L2)
  refine not_cofg_of_surjective_comp_eq_zero (Q := Q) ?_ ?_
  · intro y
    refine ⟨WithLp.toLp 2 (0, y), ?_⟩
    simp [Q]
  · ext p
    simp [Q, ex5_1_M_hilbert_apply]

private theorem ex5_1_M_eq_conj :
    ex5_1_M = (prodWithLp2Equiv L2Prod L2).conjContinuousAlgEquiv ex5_1_M_hilbert := by
  ext ⟨x, y⟩ <;> simp [ex5_1_M_hilbert, ContinuousLinearEquiv.conjContinuousAlgEquiv]

private theorem not_isOpen_singleton_zero : ¬ IsOpen ({0} : Set ℂ) := by
  intro hopen
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 (Set.mem_singleton 0)
  have hmem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hr
  exact (ne_of_gt (half_pos hr))
    (Complex.ofReal_eq_zero.mp (Set.mem_singleton_iff.mp (hball hmem)))

/-- Example 5.1 (`main.tex:1232-1276`, left/upper spectra): for all 8 left/upper spectral families
$\sigma_* \in \{\sigma_a, \sigma_l, \sigma_{SF+}, \sigma_{le}, \sigma_{aw}, \sigma_{lw},
\sigma_{ab}, \sigma_{lb}\}$, parts (i), (ii), (iii) hold, $(\sigma_*(A) \cup \sigma_*(B)) \setminus
\sigma_*(M_C) = \{0\}$ is not open, the filling-in-hole property fails, and equation (1) fails. -/
theorem example5_1_left :
    ∀ σ ∈ ([approxPointSpec, leftSpec, upperSemiFredholmSpec, leftSemiFredholmSpec,
        upperSemiWeylSpec, leftSemiWeylSpec, upperSemiBrowderSpec, leftSemiBrowderSpec] :
        List (∀ {Z : Type}, [NormedAddCommGroup Z] → [NormedSpace ℂ Z] → (Z →L[ℂ] Z) → Set ℂ)),
      (σ ex5_1_A ∪ σ ex5_1_B ∪
          (svepSet (precomp ℂ ex5_1_A : StrongDual ℂ L2Prod →L[ℂ] StrongDual ℂ L2Prod) ∩
            svepSet ex5_1_B) =
          σ ex5_1_A ∪ σ ex5_1_B ∧
        σ ex5_1_A ∪ σ ex5_1_B = Metric.sphere (0 : ℂ) 1 ∪ {0}) ∧
      (σ ex5_1_M ∪
          (svepSet (precomp ℂ ex5_1_A : StrongDual ℂ L2Prod →L[ℂ] StrongDual ℂ L2Prod) ∩
            svepSet ex5_1_B) =
          σ ex5_1_M ∧
        σ ex5_1_M = Metric.sphere (0 : ℂ) 1) ∧
      ((σ ex5_1_A ∪ σ ex5_1_B) \ σ ex5_1_M = {0} ∧
        ¬ IsOpen ((σ ex5_1_A ∪ σ ex5_1_B) \ σ ex5_1_M) ∧
        ¬ HasFillingInHole (σ ex5_1_A) (σ ex5_1_B) (σ ex5_1_M) ∧
        σ ex5_1_A ∪ σ ex5_1_B ∪
            (svepSet (precomp ℂ ex5_1_A : StrongDual ℂ L2Prod →L[ℂ] StrongDual ℂ L2Prod) ∩
              svepSet ex5_1_B) ≠
          σ ex5_1_M ∪
            (svepSet (precomp ℂ ex5_1_A : StrongDual ℂ L2Prod →L[ℂ] StrongDual ℂ L2Prod) ∩
              svepSet ex5_1_B)) := by
  have hB_svep : svepSet ex5_1_B = ∅ := svepSet_zero
  have hinter :
      svepSet (precomp ℂ ex5_1_A : StrongDual ℂ L2Prod →L[ℂ] StrongDual ℂ L2Prod) ∩
        svepSet ex5_1_B = ∅ := by
    rw [hB_svep, Set.inter_empty]
  have hA_def : ¬ ex5_1_A.range.CoFG :=
    (ContinuousLinearMap.deficiency_eq_top_iff ex5_1_A).mp
      ContinuousLinearMap.deficiency_lpDoubleShift
  have hA := isometry_left_spectra_eq_sphere ContinuousLinearMap.norm_lpDoubleShift_apply hA_def
  have hMh := isometry_left_spectra_eq_sphere norm_ex5_1_M_hilbert not_cofg_ex5_1_M_hilbert
  have h0B : (0 : ℂ) ∈ katoSpec ex5_1_B := zero_mem_katoSpec_zero_L2
  have hB_sub : spec ex5_1_B ⊆ {0} := spec_zero_subset
  have hfinish : ∀ (S_A S_B S_M : Set ℂ),
      S_A = Metric.sphere (0 : ℂ) 1 → S_B = {0} → S_M = Metric.sphere (0 : ℂ) 1 →
      (S_A ∪ S_B ∪
          (svepSet (precomp ℂ ex5_1_A : StrongDual ℂ L2Prod →L[ℂ] StrongDual ℂ L2Prod) ∩
            svepSet ex5_1_B) = S_A ∪ S_B ∧
        S_A ∪ S_B = Metric.sphere (0 : ℂ) 1 ∪ {0}) ∧
      (S_M ∪
          (svepSet (precomp ℂ ex5_1_A : StrongDual ℂ L2Prod →L[ℂ] StrongDual ℂ L2Prod) ∩
            svepSet ex5_1_B) = S_M ∧
        S_M = Metric.sphere (0 : ℂ) 1) ∧
      ((S_A ∪ S_B) \ S_M = {0} ∧ ¬ IsOpen ((S_A ∪ S_B) \ S_M) ∧
        ¬ HasFillingInHole S_A S_B S_M ∧
        S_A ∪ S_B ∪
            (svepSet (precomp ℂ ex5_1_A : StrongDual ℂ L2Prod →L[ℂ] StrongDual ℂ L2Prod) ∩
              svepSet ex5_1_B) ≠
          S_M ∪
            (svepSet (precomp ℂ ex5_1_A : StrongDual ℂ L2Prod →L[ℂ] StrongDual ℂ L2Prod) ∩
              svepSet ex5_1_B)) := by
    intro S_A S_B S_M hSA hSB hSM
    have h0ns : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) 1 := by simp
    have hdiff : (Metric.sphere (0 : ℂ) 1 ∪ {0}) \ Metric.sphere (0 : ℂ) 1 = {0} := by
      ext z; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz | rfl, hns⟩
        · exact (hns hz).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, h0ns⟩
    rw [hinter, Set.union_empty, Set.union_empty, hSA, hSB, hSM, hdiff]
    refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, not_isOpen_singleton_zero, fun hfill ↦ ?_, fun heq ↦ ?_⟩
    · have h0def :
          (0 : ℂ) ∈ fillingDefect (Metric.sphere (0 : ℂ) 1) {0} (Metric.sphere (0 : ℂ) 1) :=
        by rw [fillingDefect_def, hdiff]; rfl
      exact h0ns ((hasFillingInHole_iff.mp hfill).2.2 h0def).1
    · have : (0 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := heq ▸ Or.inr rfl
      exact h0ns this
  have hB_eq : ∀ S : Set ℂ, katoSpec ex5_1_B ⊆ S → S ⊆ spec ex5_1_B → S = {0} := fun S h1 h2 ↦
    Set.Subset.antisymm (h2.trans hB_sub) (Set.singleton_subset_iff.mpr (h1 h0B))
  have husf_ap : upperSemiFredholmSpec ex5_1_B ⊆ approxPointSpec ex5_1_B := fun μ hμ ↦ by
    rw [mem_approxPointSpec_iff]
    intro hbb
    obtain ⟨hinj, hclosed⟩ := isBoundedBelowOp_iff.mp hbb
    have hker : FiniteDimensional ℂ (ex5_1_B - μ • ContinuousLinearMap.id ℂ L2).ker := by
      rw [LinearMap.ker_eq_bot.mpr hinj]; infer_instance
    exact (mem_upperSemiFredholmSpec_iff.mp hμ) (.of_isClosed_range_of_finite_ker _ hclosed hker)
  intro σ hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · exact hfinish _ _ _ hA.1
      (hB_eq _ ((katoSpec_subset_upperSemiFredholmSpec _).trans husf_ap)
        ((approxPointSpec_subset_leftSpec _).trans (leftSpec_subset_spec _)))
      (by rw [ex5_1_M_eq_conj, approxPointSpec_conjContinuousAlgEquiv]; exact hMh.1)
  · exact hfinish _ _ _ hA.2.1
      (hB_eq _ ((katoSpec_subset_upperSemiFredholmSpec _).trans
          (husf_ap.trans (approxPointSpec_subset_leftSpec _))) (leftSpec_subset_spec _))
      (by rw [ex5_1_M_eq_conj, leftSpec_conjContinuousAlgEquiv]; exact hMh.2.1)
  · exact hfinish _ _ _ hA.2.2.1
      (hB_eq _ (katoSpec_subset_upperSemiFredholmSpec _)
        ((upperSemiFredholmSpec_subset_upperSemiWeylSpec _).trans
          ((upperSemiWeylSpec_subset_upperSemiBrowderSpec _).trans
            ((upperSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _)))))
      (by rw [ex5_1_M_eq_conj, upperSemiFredholmSpec_conjContinuousAlgEquiv]; exact hMh.2.2.1)
  · exact hfinish _ _ _ hA.2.2.2.1
      (hB_eq _ ((katoSpec_subset_thirdKatoSpec _).trans
          (thirdKatoSpec_subset_leftSemiFredholmSpec _))
        ((leftSemiFredholmSpec_subset_leftSemiWeylSpec _).trans
          ((leftSemiWeylSpec_subset_leftSemiBrowderSpec _).trans
            ((leftSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _)))))
      (by rw [ex5_1_M_eq_conj, leftSemiFredholmSpec_conjContinuousAlgEquiv]; exact hMh.2.2.2.1)
  · exact hfinish _ _ _ hA.2.2.2.2.1
      (hB_eq _ ((katoSpec_subset_upperSemiFredholmSpec _).trans
          (upperSemiFredholmSpec_subset_upperSemiWeylSpec _))
        ((upperSemiWeylSpec_subset_upperSemiBrowderSpec _).trans
          ((upperSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _))))
      (by rw [ex5_1_M_eq_conj, upperSemiWeylSpec_conjContinuousAlgEquiv]; exact hMh.2.2.2.2.1)
  · exact hfinish _ _ _ hA.2.2.2.2.2.1
      (hB_eq _ ((katoSpec_subset_thirdKatoSpec _).trans
          ((thirdKatoSpec_subset_leftSemiFredholmSpec _).trans
            (leftSemiFredholmSpec_subset_leftSemiWeylSpec _)))
        ((leftSemiWeylSpec_subset_leftSemiBrowderSpec _).trans
          ((leftSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _))))
      (by rw [ex5_1_M_eq_conj, leftSemiWeylSpec_conjContinuousAlgEquiv]; exact hMh.2.2.2.2.2.1)
  · exact hfinish _ _ _ hA.2.2.2.2.2.2.1
      (hB_eq _ ((katoSpec_subset_upperSemiFredholmSpec _).trans
          ((upperSemiFredholmSpec_subset_upperSemiWeylSpec _).trans
            (upperSemiWeylSpec_subset_upperSemiBrowderSpec _)))
        ((upperSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _)))
      (by
        rw [ex5_1_M_eq_conj, upperSemiBrowderSpec_conjContinuousAlgEquiv]
        exact hMh.2.2.2.2.2.2.1)
  · exact hfinish _ _ _ hA.2.2.2.2.2.2.2.1
      (hB_eq _ ((katoSpec_subset_thirdKatoSpec _).trans
          ((thirdKatoSpec_subset_leftSemiFredholmSpec _).trans
            ((leftSemiFredholmSpec_subset_leftSemiWeylSpec _).trans
              (leftSemiWeylSpec_subset_leftSemiBrowderSpec _))))
        ((leftSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _)))
      (by
        rw [ex5_1_M_eq_conj, leftSemiBrowderSpec_conjContinuousAlgEquiv]
        exact hMh.2.2.2.2.2.2.2.1)

/-- Dual Example 5.1 operators: $A' = 0$, $B' = A^\dagger$, $C' = C^\dagger$, and
$M_{C'} = \begin{pmatrix} 0 & C^\dagger \\ 0 & A^\dagger \end{pmatrix}$ on `L2 × L2Prod`. -/
def ex5_1_dual_A : L2 →L[ℂ] L2 := 0
/-- Lower-right block $B' = A^\dagger$ for the dual of Example 5.1. -/
def ex5_1_dual_B : L2Prod →L[ℂ] L2Prod := ex5_1_A†
/-- Upper-right corner $C' = C^\dagger$ for the dual of Example 5.1. -/
def ex5_1_dual_C : L2Prod →L[ℂ] L2 := ex5_1_C†
/-- The dual $2 \times 2$ block operator $M_{C'}$ of Example 5.1. -/
def ex5_1_dual_M : (L2 × L2Prod) →L[ℂ] (L2 × L2Prod) :=
  upperTriangularBlock ex5_1_dual_A ex5_1_dual_B ex5_1_dual_C

private theorem ex5_1_dual_M_eq_conj :
    ex5_1_dual_M =
      (prodSwapWithLp2Equiv L2Prod L2).conjContinuousAlgEquiv (ex5_1_M_hilbert†) := by
  have hadj : ∀ (u : L2Prod) (v : L2),
      (ex5_1_M_hilbert†) (WithLp.toLp 2 (u, v)) =
        WithLp.toLp 2 ((ex5_1_A†) u, (ex5_1_C†) u) := by
    intro u v
    apply ext_inner_left ℂ
    intro p
    rw [ContinuousLinearMap.adjoint_inner_right, ex5_1_M_hilbert_apply]
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪ex5_1_A (WithLp.ofLp p).1 + ex5_1_C (WithLp.ofLp p).2, u⟫_ℂ + ⟪(0 : L2), v⟫_ℂ =
      ⟪(WithLp.ofLp p).1, (ex5_1_A†) u⟫_ℂ + ⟪(WithLp.ofLp p).2, (ex5_1_C†) u⟫_ℂ
    simp only [inner_zero_left, add_zero, inner_add_left,
      ContinuousLinearMap.adjoint_inner_right]
  refine ContinuousLinearMap.ext fun ⟨v, u⟩ ↦ Prod.ext ?_ ?_
  · change ((upperTriangularBlock ex5_1_dual_A ex5_1_dual_B ex5_1_dual_C) (v, u)).1 =
      ((prodSwapWithLp2Equiv L2Prod L2)
        ((ex5_1_M_hilbert†) ((prodSwapWithLp2Equiv L2Prod L2).symm (v, u)))).1
    rw [upperTriangularBlock_apply, prodSwapWithLp2Equiv_symm_apply, hadj u v,
      prodSwapWithLp2Equiv_apply]
    simp [ex5_1_dual_A, ex5_1_dual_C]
  · change ((upperTriangularBlock ex5_1_dual_A ex5_1_dual_B ex5_1_dual_C) (v, u)).2 =
      ((prodSwapWithLp2Equiv L2Prod L2)
        ((ex5_1_M_hilbert†) ((prodSwapWithLp2Equiv L2Prod L2).symm (v, u)))).2
    rw [upperTriangularBlock_apply, prodSwapWithLp2Equiv_symm_apply, hadj u v,
      prodSwapWithLp2Equiv_apply]
    rfl

/-- Example 5.1 (`main.tex:1271-1276`, right/lower spectra by duality): for all 8 right/lower
spectral families $\sigma_* \in \{\sigma_{su}, \sigma_r, \sigma_{SF-}, \sigma_{re}, \sigma_{sw},
\sigma_{rw}, \sigma_{sb}, \sigma_{rb}\}$, equation (1) and the filling-in-hole property fail. -/
theorem example5_1_right :
    ∀ σ ∈ ([defectSpec, rightSpec, lowerSemiFredholmSpec, rightSemiFredholmSpec,
        lowerSemiWeylSpec, rightSemiWeylSpec, lowerSemiBrowderSpec, rightSemiBrowderSpec] :
        List (∀ {Z : Type}, [NormedAddCommGroup Z] → [NormedSpace ℂ Z] → (Z →L[ℂ] Z) → Set ℂ)),
      (σ ex5_1_dual_A ∪ σ ex5_1_dual_B ∪
          (svepSet (precomp ℂ ex5_1_dual_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
            svepSet ex5_1_dual_B) =
          σ ex5_1_dual_A ∪ σ ex5_1_dual_B ∧
        σ ex5_1_dual_A ∪ σ ex5_1_dual_B = Metric.sphere (0 : ℂ) 1 ∪ {0}) ∧
      (σ ex5_1_dual_M ∪
          (svepSet (precomp ℂ ex5_1_dual_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
            svepSet ex5_1_dual_B) =
          σ ex5_1_dual_M ∧
        σ ex5_1_dual_M = Metric.sphere (0 : ℂ) 1) ∧
      ((σ ex5_1_dual_A ∪ σ ex5_1_dual_B) \ σ ex5_1_dual_M = {0} ∧
        ¬ IsOpen ((σ ex5_1_dual_A ∪ σ ex5_1_dual_B) \ σ ex5_1_dual_M) ∧
        ¬ HasFillingInHole (σ ex5_1_dual_A) (σ ex5_1_dual_B) (σ ex5_1_dual_M) ∧
        σ ex5_1_dual_A ∪ σ ex5_1_dual_B ∪
            (svepSet (precomp ℂ ex5_1_dual_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
              svepSet ex5_1_dual_B) ≠
          σ ex5_1_dual_M ∪
            (svepSet (precomp ℂ ex5_1_dual_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
              svepSet ex5_1_dual_B)) := by
  have hpre0 : (precomp ℂ ex5_1_dual_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = 0 := by
    ext φ x; simp [ex5_1_dual_A]
  have hinter :
      svepSet (precomp ℂ ex5_1_dual_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
        svepSet ex5_1_dual_B = ∅ := by
    rw [hpre0, svepSet_zero, Set.empty_inter]
  have hA_def : ¬ ex5_1_A.range.CoFG :=
    (ContinuousLinearMap.deficiency_eq_top_iff ex5_1_A).mp
      ContinuousLinearMap.deficiency_lpDoubleShift
  have hB := adjoint_isometry_right_spectra_eq_sphere
    ContinuousLinearMap.norm_lpDoubleShift_apply hA_def
  have hMh := adjoint_isometry_right_spectra_eq_sphere
    norm_ex5_1_M_hilbert not_cofg_ex5_1_M_hilbert
  have h0A : (0 : ℂ) ∈ katoSpec ex5_1_dual_A := zero_mem_katoSpec_zero_L2
  have hA_sub : spec ex5_1_dual_A ⊆ {0} := spec_zero_subset
  have hA_eq : ∀ S : Set ℂ, katoSpec ex5_1_dual_A ⊆ S → S ⊆ spec ex5_1_dual_A → S = {0} :=
    fun S h1 h2 ↦ Set.Subset.antisymm (h2.trans hA_sub) (Set.singleton_subset_iff.mpr (h1 h0A))
  have hlsf_def : lowerSemiFredholmSpec ex5_1_dual_A ⊆ defectSpec ex5_1_dual_A := fun μ hμ ↦ by
    rw [mem_defectSpec_iff]
    intro hsurj
    apply mem_lowerSemiFredholmSpec_iff.mp hμ
    refine .of_cofg_range _ ?_
    rw [LinearMap.range_eq_top.mpr hsurj]; exact Submodule.CoFG.top
  have hfinish : ∀ (S_A S_B S_M : Set ℂ),
      S_A = {0} → S_B = Metric.sphere (0 : ℂ) 1 → S_M = Metric.sphere (0 : ℂ) 1 →
      (S_A ∪ S_B ∪
          (svepSet (precomp ℂ ex5_1_dual_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
            svepSet ex5_1_dual_B) = S_A ∪ S_B ∧
        S_A ∪ S_B = Metric.sphere (0 : ℂ) 1 ∪ {0}) ∧
      (S_M ∪
          (svepSet (precomp ℂ ex5_1_dual_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
            svepSet ex5_1_dual_B) = S_M ∧
        S_M = Metric.sphere (0 : ℂ) 1) ∧
      ((S_A ∪ S_B) \ S_M = {0} ∧ ¬ IsOpen ((S_A ∪ S_B) \ S_M) ∧
        ¬ HasFillingInHole S_A S_B S_M ∧
        S_A ∪ S_B ∪
            (svepSet (precomp ℂ ex5_1_dual_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
              svepSet ex5_1_dual_B) ≠
          S_M ∪
            (svepSet (precomp ℂ ex5_1_dual_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
              svepSet ex5_1_dual_B)) := by
    intro S_A S_B S_M hSA hSB hSM
    have h0ns : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) 1 := by simp
    have hdiff : ({0} ∪ Metric.sphere (0 : ℂ) 1) \ Metric.sphere (0 : ℂ) 1 = {0} := by
      ext z; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hz, hns⟩
        · rfl
        · exact (hns hz).elim
      · rintro rfl; exact ⟨Or.inl rfl, h0ns⟩
    rw [hinter, Set.union_empty, Set.union_empty, hSA, hSB, hSM, hdiff]
    refine ⟨⟨rfl, Set.union_comm _ _⟩, ⟨rfl, rfl⟩, rfl, not_isOpen_singleton_zero,
      fun hfill ↦ ?_, fun heq ↦ ?_⟩
    · have h0def :
          (0 : ℂ) ∈ fillingDefect {0} (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) :=
        by rw [fillingDefect_def, hdiff]; rfl
      exact h0ns ((hasFillingInHole_iff.mp hfill).2.2 h0def).2
    · have : (0 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := heq ▸ Or.inl rfl
      exact h0ns this
  intro σ hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · exact hfinish _ _ _
      (hA_eq _ ((katoSpec_subset_lowerSemiFredholmSpec _).trans hlsf_def)
        ((defectSpec_subset_rightSpec _).trans (rightSpec_subset_spec _)))
      hB.1 (by rw [ex5_1_dual_M_eq_conj, defectSpec_conjContinuousAlgEquiv]; exact hMh.1)
  · exact hfinish _ _ _
      (hA_eq _ ((katoSpec_subset_lowerSemiFredholmSpec _).trans
          (hlsf_def.trans (defectSpec_subset_rightSpec _))) (rightSpec_subset_spec _))
      hB.2.1 (by rw [ex5_1_dual_M_eq_conj, rightSpec_conjContinuousAlgEquiv]; exact hMh.2.1)
  · exact hfinish _ _ _
      (hA_eq _ (katoSpec_subset_lowerSemiFredholmSpec _)
        ((lowerSemiFredholmSpec_subset_lowerSemiWeylSpec _).trans
          ((lowerSemiWeylSpec_subset_lowerSemiBrowderSpec _).trans
            ((lowerSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _)))))
      hB.2.2.1
      (by rw [ex5_1_dual_M_eq_conj, lowerSemiFredholmSpec_conjContinuousAlgEquiv]; exact hMh.2.2.1)
  · exact hfinish _ _ _
      (hA_eq _ ((katoSpec_subset_thirdKatoSpec _).trans
          (thirdKatoSpec_subset_rightSemiFredholmSpec _))
        ((rightSemiFredholmSpec_subset_rightSemiWeylSpec _).trans
          ((rightSemiWeylSpec_subset_rightSemiBrowderSpec _).trans
            ((rightSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _)))))
      hB.2.2.2.1
      (by
        rw [ex5_1_dual_M_eq_conj, rightSemiFredholmSpec_conjContinuousAlgEquiv]
        exact hMh.2.2.2.1)
  · exact hfinish _ _ _
      (hA_eq _ ((katoSpec_subset_lowerSemiFredholmSpec _).trans
          (lowerSemiFredholmSpec_subset_lowerSemiWeylSpec _))
        ((lowerSemiWeylSpec_subset_lowerSemiBrowderSpec _).trans
          ((lowerSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _))))
      hB.2.2.2.2.1
      (by rw [ex5_1_dual_M_eq_conj, lowerSemiWeylSpec_conjContinuousAlgEquiv]; exact hMh.2.2.2.2.1)
  · exact hfinish _ _ _
      (hA_eq _ ((katoSpec_subset_thirdKatoSpec _).trans
          ((thirdKatoSpec_subset_rightSemiFredholmSpec _).trans
            (rightSemiFredholmSpec_subset_rightSemiWeylSpec _)))
        ((rightSemiWeylSpec_subset_rightSemiBrowderSpec _).trans
          ((rightSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _))))
      hB.2.2.2.2.2.1
      (by
        rw [ex5_1_dual_M_eq_conj, rightSemiWeylSpec_conjContinuousAlgEquiv]
        exact hMh.2.2.2.2.2.1)
  · exact hfinish _ _ _
      (hA_eq _ ((katoSpec_subset_lowerSemiFredholmSpec _).trans
          ((lowerSemiFredholmSpec_subset_lowerSemiWeylSpec _).trans
            (lowerSemiWeylSpec_subset_lowerSemiBrowderSpec _)))
        ((lowerSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _)))
      hB.2.2.2.2.2.2.1
      (by
        rw [ex5_1_dual_M_eq_conj, lowerSemiBrowderSpec_conjContinuousAlgEquiv]
        exact hMh.2.2.2.2.2.2.1)
  · exact hfinish _ _ _
      (hA_eq _ ((katoSpec_subset_thirdKatoSpec _).trans
          ((thirdKatoSpec_subset_rightSemiFredholmSpec _).trans
            ((rightSemiFredholmSpec_subset_rightSemiWeylSpec _).trans
              (rightSemiWeylSpec_subset_rightSemiBrowderSpec _))))
        ((rightSemiBrowderSpec_subset_browderSpec _).trans (browderSpec_subset_spec _)))
      hB.2.2.2.2.2.2.2.1
      (by
        rw [ex5_1_dual_M_eq_conj, rightSemiBrowderSpec_conjContinuousAlgEquiv]
        exact hMh.2.2.2.2.2.2.2.1)

/-- Erratum counterexample for Intro Eq. (9) (`main.tex:336-338`): using the Example 5.1 triple
$(A, B, C)$ at $\lambda = 0$, $S(A) = S(B) = S(B^*) = \emptyset$ and $0 \in \sigma_*(B) \setminus
\sigma_*(M_C)$, refuting
$\sigma_*(M_C) \cup S(A) \cup S(B) \cup S(B^*) = \sigma_*(A) \cup \sigma_*(B) \cup S(A) \cup S(B)
\cup S(B^*)$ for $\sigma_* \in \{\sigma_K, \sigma_{K_3}, \sigma_{SF0}, \sigma_{lr}\}$. -/
theorem intro_eq9_erratum_counterexample :
    svepSet ex5_1_A = ∅ ∧ svepSet ex5_1_B = ∅ ∧
      svepSet (precomp ℂ ex5_1_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ ∧
      ∀ σ ∈ ([katoSpec, thirdKatoSpec, sf0Spec, lrSpec] :
          List (∀ {Z : Type}, [NormedAddCommGroup Z] → [NormedSpace ℂ Z] → (Z →L[ℂ] Z) → Set ℂ)),
        (0 : ℂ) ∉ σ ex5_1_M ∧ (0 : ℂ) ∈ σ ex5_1_B ∧
        σ ex5_1_M ∪ svepSet ex5_1_A ∪ svepSet ex5_1_B ∪
            svepSet (precomp ℂ ex5_1_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ≠
          σ ex5_1_A ∪ σ ex5_1_B ∪ svepSet ex5_1_A ∪ svepSet ex5_1_B ∪
            svepSet (precomp ℂ ex5_1_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) := by
  have hSA : svepSet ex5_1_A = ∅ :=
    svepSet_eq_empty_of_isometry ContinuousLinearMap.norm_lpDoubleShift_apply
  have hSB : svepSet ex5_1_B = ∅ := svepSet_zero
  have hpre0 : (precomp ℂ ex5_1_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = 0 := by
    ext φ x; simp [ex5_1_B]
  have hSBs : svepSet (precomp ℂ ex5_1_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ := by
    rw [hpre0]; exact svepSet_zero
  have hMh := isometry_left_spectra_eq_sphere norm_ex5_1_M_hilbert not_cofg_ex5_1_M_hilbert
  have h0ns : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) 1 := by simp
  have h0B : (0 : ℂ) ∈ katoSpec ex5_1_B := zero_mem_katoSpec_zero_L2
  have hli_M : ex5_1_M.HasLeftInverse := by
    have hli_h : ex5_1_M_hilbert.HasLeftInverse :=
      hasLeftInverse_of_isBoundedBelowOp_hilbert
        (by simpa using isBoundedBelowOp_sub_of_isometry norm_ex5_1_M_hilbert (μ := 0) (by simp))
    obtain ⟨L, hL⟩ := hli_h
    let e := prodWithLp2Equiv L2Prod L2
    refine ⟨(e : WithLp 2 (L2Prod × L2) →L[ℂ] L2Prod × L2).comp
      (L.comp (e.symm : L2Prod × L2 →L[ℂ] WithLp 2 (L2Prod × L2))), fun p ↦ ?_⟩
    change e (L (e.symm (ex5_1_M p))) = p
    have hconj : e.symm (ex5_1_M p) = ex5_1_M_hilbert (e.symm p) := by
      simp [ex5_1_M_hilbert, ContinuousLinearEquiv.conjContinuousAlgEquiv, e]
    rw [hconj, hL, e.apply_symm_apply]
  have h0nM_lr : (0 : ℂ) ∉ lrSpec ex5_1_M := by
    rw [mem_lrSpec_iff, not_not, zero_smul, sub_zero, isOneSidedInvertible_iff]
    exact Or.inl hli_M
  refine ⟨hSA, hSB, hSBs, fun σ hσ ↦ ?_⟩
  have hstep : (0 : ℂ) ∉ σ ex5_1_M → (0 : ℂ) ∈ σ ex5_1_B →
      (0 : ℂ) ∉ σ ex5_1_M ∧ (0 : ℂ) ∈ σ ex5_1_B ∧
      σ ex5_1_M ∪ svepSet ex5_1_A ∪ svepSet ex5_1_B ∪
          svepSet (precomp ℂ ex5_1_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ≠
        σ ex5_1_A ∪ σ ex5_1_B ∪ svepSet ex5_1_A ∪ svepSet ex5_1_B ∪
          svepSet (precomp ℂ ex5_1_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) := by
    intro hnM hB
    refine ⟨hnM, hB, fun heq ↦ ?_⟩
    rw [hSA, hSB, hSBs, Set.union_empty, Set.union_empty, Set.union_empty,
      Set.union_empty, Set.union_empty, Set.union_empty] at heq
    exact hnM (heq.symm ▸ Or.inr hB)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl <;> dsimp only
  · exact hstep (fun h ↦ h0nM_lr (sf0Spec_subset_lrSpec _ (katoSpec_subset_sf0Spec _ h))) h0B
  · exact hstep (by
      dsimp only
      rw [ex5_1_M_eq_conj, thirdKatoSpec_conjContinuousAlgEquiv, hMh.2.2.2.2.2.2.2.2.2.1]
      exact h0ns)
      (katoSpec_subset_thirdKatoSpec _ h0B)
  · exact hstep (fun h ↦ h0nM_lr (sf0Spec_subset_lrSpec _ h)) (katoSpec_subset_sf0Spec _ h0B)
  · exact hstep h0nM_lr (sf0Spec_subset_lrSpec _ (katoSpec_subset_sf0Spec _ h0B))

/-! ### 2. Example 5.2 (`main.tex:1283-1296`) -/

private def diagInv : L2 →L[ℂ] L2 := by
  have hinv_le : ∀ n : ℕ, ‖((n + 1 : ℂ)⁻¹)‖ ≤ 1 := fun n ↦ by
    rw [norm_inv]
    have hge : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
      have hnorm : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
        rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact inv_le_one_of_one_le₀ hge
  have hmem : ∀ x : L2, Memℓp (fun n : ℕ ↦ ((n + 1 : ℂ)⁻¹) * x n) 2 := by
    intro x
    have hx : Memℓp (x : ℕ → ℂ) 2 := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hx
    rw [norm_mul]
    have hmul : ‖((n + 1 : ℂ)⁻¹)‖ * ‖x n‖ ≤ ‖x n‖ := by
      simpa using mul_le_mul_of_nonneg_right (hinv_le n) (norm_nonneg (x n))
    exact Real.rpow_le_rpow (by positivity) hmul (by norm_num)
  let L : L2 →ₗ[ℂ] L2 :=
    { toFun := fun x ↦ ⟨fun n ↦ ((n + 1 : ℂ)⁻¹) * x n, hmem x⟩
      map_add' := fun x y ↦ by
        ext n
        change ((n + 1 : ℂ)⁻¹) * (x n + y n) = ((n + 1 : ℂ)⁻¹) * x n + ((n + 1 : ℂ)⁻¹) * y n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change ((n + 1 : ℂ)⁻¹) * (c * x n) = c * (((n + 1 : ℂ)⁻¹) * x n)
        ring }
  refine L.mkContinuous 1 fun x ↦ ?_
  rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
  have hx : Memℓp (x : ℕ → ℂ) 2 := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx
  have hLx : Memℓp (L x : ℕ → ℂ) 2 := lp.memℓp (L x)
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hLx
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hLx hx
  change ‖((n + 1 : ℂ)⁻¹) * x n‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x n‖ ^ (2 : ℝ≥0∞).toReal
  rw [norm_mul]
  exact Real.rpow_le_rpow (by positivity)
    (by simpa using mul_le_mul_of_nonneg_right (hinv_le n) (norm_nonneg (x n))) (by norm_num)

private theorem diagInv_apply (x : L2) (n : ℕ) : diagInv x n = ((n + 1 : ℂ)⁻¹) * x n := rfl

/-- Example 5.2 operator $A$: $A e_i = \frac{1}{i+1} e_{2i+1}$
(1-based: $A e_k = \frac{1}{k} e_{2k}$). -/
def ex5_2_A : L2 →L[ℂ] L2 := oddSlotIsometry.comp diagInv

/-- Example 5.2 operator $B$: $B e_0 = 0$, $B e_{i+1} = \frac{1}{i+2} e_i$
(1-based: $B e_1 = 0$, $B e_k = \frac{1}{k} e_{k-1}$ for $k \ge 2$). -/
def ex5_2_B : L2 →L[ℂ] L2 := (InnerProductSpace.lpLeftShift ℂ ℂ).comp diagInv

/-- Example 5.2 operator $C$: $C e_i = e_{2i}$ (1-based: $C e_k = e_{2k-1}$). -/
def ex5_2_C : L2 →L[ℂ] L2 := evenSlotIsometry

/-- The $2 \times 2$ block operator $M_C$ of Example 5.2. -/
def ex5_2_M : (L2 × L2) →L[ℂ] (L2 × L2) := upperTriangularBlock ex5_2_A ex5_2_B ex5_2_C

theorem ex5_2_A_single (i : ℕ) :
    ex5_2_A (lp.single 2 i (1 : ℂ)) = ((i + 1 : ℂ)⁻¹) • lp.single 2 (2 * i + 1) (1 : ℂ) := by
  ext n
  by_cases h : n = 2 * i + 1
  · subst h
    simp [ex5_2_A, comp_apply, oddSlotIsometry_apply_odd, diagInv_apply]
  · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
      Pi.single_eq_of_ne h, mul_zero]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp [ex5_2_A, comp_apply, oddSlotIsometry_apply_even]
    · have hki : k ≠ i := fun hki ↦ h (by omega)
      simp [ex5_2_A, comp_apply, oddSlotIsometry_apply_odd, diagInv_apply,
        lp.single_apply, Pi.single_eq_of_ne hki]

theorem ex5_2_B_single_zero : ex5_2_B (lp.single 2 0 (1 : ℂ)) = 0 := by
  ext n
  simp [ex5_2_B, comp_apply, InnerProductSpace.lpLeftShift_apply, diagInv_apply, lp.single_apply]

theorem ex5_2_B_single_succ (i : ℕ) :
    ex5_2_B (lp.single 2 (i + 1) (1 : ℂ)) = ((i + 2 : ℂ)⁻¹) • lp.single 2 i (1 : ℂ) := by
  ext n
  by_cases h : n = i
  · subst h
    simp only [ex5_2_B, comp_apply, InnerProductSpace.lpLeftShift_apply, diagInv_apply,
      lp.single_apply_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_one]
    push_cast; ring
  · simp [ex5_2_B, comp_apply, InnerProductSpace.lpLeftShift_apply, diagInv_apply,
      lp.single_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne (show n + 1 ≠ i + 1 by omega)]

theorem ex5_2_C_single (i : ℕ) :
    ex5_2_C (lp.single 2 i (1 : ℂ)) = lp.single 2 (2 * i) (1 : ℂ) :=
  evenSlotIsometry_single i 1

private theorem ex5_2_A_apply_even (x : L2) (k : ℕ) : ex5_2_A x (2 * k) = 0 := by
  rw [ex5_2_A, comp_apply, oddSlotIsometry_apply_even]

private theorem ex5_2_A_apply_odd (x : L2) (k : ℕ) :
    ex5_2_A x (2 * k + 1) = ((k + 1 : ℂ)⁻¹) * x k := by
  rw [ex5_2_A, comp_apply, oddSlotIsometry_apply_odd, diagInv_apply]

private theorem norm_ex5_2_A_pow (n : ℕ) :
    (∀ (x : L2) (j : ℕ), j < n → ((ex5_2_A ^ n) x) j = 0) ∧
      ‖ex5_2_A ^ n‖ ≤ ((n.factorial : ℝ))⁻¹ := by
  induction n with
  | zero =>
    refine ⟨fun _ _ h ↦ (Nat.not_lt_zero _ h).elim, ?_⟩
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    have hsupp : ∀ (x : L2) (j : ℕ), j < n + 1 → ((ex5_2_A ^ (n + 1)) x) j = 0 := by
      intro x j hj
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · exact ex5_2_A_apply_even _ k
      · rw [ex5_2_A_apply_odd, ih.1 x k (by omega), mul_zero]
    have hnorm : ‖ex5_2_A ^ (n + 1)‖ ≤ (((n + 1).factorial : ℝ))⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      set y : L2 := (ex5_2_A ^ n) x
      have hy0 : ∀ j < n, y j = 0 := ih.1 x
      have hAy : ‖ex5_2_A y‖ ≤ ((n + 1 : ℝ))⁻¹ * ‖y‖ := by
        rw [ex5_2_A, comp_apply, norm_oddSlotIsometry]
        rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
          lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        have hpos : (0 : ℝ) ≤ ((n + 1 : ℝ))⁻¹ := by positivity
        have hscale : ((n + 1 : ℝ))⁻¹ =
            (((n + 1 : ℝ))⁻¹ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) := by
          rw [← Real.rpow_mul hpos]; norm_num
        rw [hscale, ← Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity),
          ← tsum_mul_left]
        refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
        have hsum1 : Memℓp (diagInv y : ℕ → ℂ) 2 := lp.memℓp (diagInv y)
        have hsum2 : Memℓp (y : ℕ → ℂ) 2 := lp.memℓp y
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hsum1 hsum2
        refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum1 (hsum2.mul_left _)
        by_cases hj : j < n
        · simp [diagInv_apply, hy0 j hj]
        · rw [diagInv_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : ‖((j + 1 : ℂ)⁻¹)‖ ≤ ((n + 1 : ℝ))⁻¹ := by
            rw [norm_inv]
            have hnorm_j : ‖(j + 1 : ℂ)‖ = (j : ℝ) + 1 := by
              rw [show (j + 1 : ℂ) = ((j + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
                Real.norm_of_nonneg (by positivity)]
            rw [hnorm_j]
            exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ j + 1))
          exact Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
      calc ‖(ex5_2_A ^ (n + 1)) x‖
          = ‖ex5_2_A y‖ := by rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
        _ ≤ ((n + 1 : ℝ))⁻¹ * ‖y‖ := hAy
        _ ≤ ((n + 1 : ℝ))⁻¹ * (‖ex5_2_A ^ n‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left ((ex5_2_A ^ n).le_opNorm x) (by positivity)
        _ ≤ ((n + 1 : ℝ))⁻¹ * (((n.factorial : ℝ))⁻¹ * ‖x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ih.2 (norm_nonneg x)) (by positivity)
        _ = (((n + 1).factorial : ℝ))⁻¹ * ‖x‖ := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc]; push_cast; rfl
    exact ⟨hsupp, hnorm⟩

private theorem norm_ex5_2_B_pow_apply (n : ℕ) (x : L2) (j : ℕ) :
    ‖((ex5_2_B ^ n) x) j‖ ≤
      ((j + 1).factorial : ℝ) / ((j + 1 + n).factorial : ℝ) * ‖x (j + n)‖ := by
  induction n generalizing j with
  | zero =>
    have hne : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [div_self hne]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ex5_2_B, comp_apply,
      InnerProductSpace.lpLeftShift_apply, diagInv_apply, norm_mul, norm_inv]
    have hnorm_j : ‖(((j + 1 : ℕ) : ℂ) + 1)‖ = (j : ℝ) + 2 := by
      rw [show (((j + 1 : ℕ) : ℂ) + 1) = (((j : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm_j]
    calc ((j : ℝ) + 2)⁻¹ * ‖((ex5_2_B ^ n) x) (j + 1)‖
        ≤ ((j : ℝ) + 2)⁻¹ *
            (((j + 2).factorial : ℝ) / ((j + 2 + n).factorial : ℝ) * ‖x (j + 1 + n)‖) :=
          mul_le_mul_of_nonneg_left (ih (j + 1)) (by positivity)
      _ = ((j + 1).factorial : ℝ) / ((j + 1 + (n + 1)).factorial : ℝ) * ‖x (j + (n + 1))‖ := by
          have hfac : ((j + 2).factorial : ℝ) = ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) := by
            rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
            push_cast; ring
          have hidx1 : j + 2 + n = j + 1 + (n + 1) := by omega
          have hidx2 : j + 1 + n = j + (n + 1) := by omega
          rw [hidx1, hidx2, hfac]
          have hne : (j : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hne]

private theorem norm_ex5_2_B_pow (n : ℕ) : ‖ex5_2_B ^ n‖ ≤ ((n.factorial : ℝ))⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hpos : (0 : ℝ) ≤ ((n.factorial : ℝ))⁻¹ := by positivity
  have hscale : ((n.factorial : ℝ))⁻¹ =
      (((n.factorial : ℝ))⁻¹ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) := by
    rw [← Real.rpow_mul hpos]; norm_num
  rw [hscale, ← Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity), ← tsum_mul_left]
  refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
  have hsum1 : Memℓp (((ex5_2_B ^ n) x : L2) : ℕ → ℂ) 2 := lp.memℓp ((ex5_2_B ^ n) x)
  have hsum2 : Memℓp (x : ℕ → ℂ) 2 := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hsum1 hsum2
  have hshift_sum : Summable (fun j : ℕ ↦
      ((n.factorial : ℝ))⁻¹ ^ (2 : ℝ≥0∞).toReal * ‖x (j + n)‖ ^ (2 : ℝ≥0∞).toReal) :=
    ((summable_nat_add_iff n).mpr hsum2).mul_left _
  have hle1 : ∑' j : ℕ, ‖((ex5_2_B ^ n) x) j‖ ^ (2 : ℝ≥0∞).toReal ≤
      ∑' j : ℕ, ((n.factorial : ℝ))⁻¹ ^ (2 : ℝ≥0∞).toReal *
        ‖x (j + n)‖ ^ (2 : ℝ≥0∞).toReal := by
    refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum1 hshift_sum
    have hcoeff : ((j + 1).factorial : ℝ) / ((j + 1 + n).factorial : ℝ) ≤
        ((n.factorial : ℝ))⁻¹ := by
      have hdvd : (j + 1).factorial * n.factorial ∣ (j + 1 + n).factorial :=
        Nat.factorial_mul_factorial_dvd_factorial_add (j + 1) n
      have hle_nat : (j + 1).factorial * n.factorial ≤ (j + 1 + n).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _) hdvd
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      rw [inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      exact_mod_cast hle_nat
    have hterm : ‖((ex5_2_B ^ n) x) j‖ ≤ ((n.factorial : ℝ))⁻¹ * ‖x (j + n)‖ :=
      (norm_ex5_2_B_pow_apply n x j).trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
    rw [← Real.mul_rpow hpos (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hterm (by norm_num)
  refine hle1.trans ?_
  rw [tsum_mul_left, tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsplit := hsum2.sum_add_tsum_nat_add n
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range n, ‖x i‖ ^ (2 : ℝ≥0∞).toReal :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

private theorem ex5_2_B_pow_single_ne_zero (n : ℕ) :
    ((ex5_2_B ^ n) (lp.single 2 n (1 : ℂ))) 0 ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, comp_apply, ex5_2_B_single_succ, map_smul,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast (show n + 2 ≠ 0 by omega))) ih

private theorem ex5_2_B_pow_succ_single_eq_zero (n : ℕ) :
    (ex5_2_B ^ (n + 1)) (lp.single 2 n (1 : ℂ)) = 0 := by
  induction n with
  | zero => simpa using ex5_2_B_single_zero
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, comp_apply, ex5_2_B_single_succ, map_smul, ih,
      smul_zero]

/-- Example 5.2 (`main.tex:1283-1296`): $\sigma_{asc}(A) = \emptyset$, $\sigma_{asc}(B) = \{0\}$,
$\sigma_{asc}(M_C) = \emptyset$, and $S(A) = S(A^*) = S(B) = S(B^*) = \emptyset$, so the ascent
spectrum does not satisfy equations (1)–(9). -/
theorem example5_2 :
    ascentSpec ex5_2_A = ∅ ∧ ascentSpec ex5_2_B = {0} ∧ ascentSpec ex5_2_M = ∅ ∧
      svepSet ex5_2_A = ∅ ∧
      svepSet (precomp ℂ ex5_2_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ ∧
      svepSet ex5_2_B = ∅ ∧
      svepSet (precomp ℂ ex5_2_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ ∧
      ({0} : Set ℂ) = ascentSpec ex5_2_A ∪ ascentSpec ex5_2_B ∧
      ascentSpec ex5_2_A ∪ ascentSpec ex5_2_B =
        ascentSpec ex5_2_A ∪ ascentSpec ex5_2_B ∪ svepSet ex5_2_A ∪
          svepSet (precomp ℂ ex5_2_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪
          svepSet ex5_2_B ∪
          svepSet (precomp ℂ ex5_2_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∧
      ascentSpec ex5_2_M ∪ svepSet ex5_2_A ∪
          svepSet (precomp ℂ ex5_2_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪
          svepSet ex5_2_B ∪
          svepSet (precomp ℂ ex5_2_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ ∧
      ascentSpec ex5_2_A ∪ ascentSpec ex5_2_B ∪ svepSet ex5_2_A ∪
          svepSet (precomp ℂ ex5_2_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪
          svepSet ex5_2_B ∪
          svepSet (precomp ℂ ex5_2_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ≠
        ascentSpec ex5_2_M ∪ svepSet ex5_2_A ∪
          svepSet (precomp ℂ ex5_2_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∪
          svepSet ex5_2_B ∪
          svepSet (precomp ℂ ex5_2_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) := by
  have hspecA : spec ex5_2_A ⊆ {0} :=
    spec_subset_zero_of_norm_pow_le_inv_factorial fun n ↦ (norm_ex5_2_A_pow n).2
  have hspecB : spec ex5_2_B ⊆ {0} :=
    spec_subset_zero_of_norm_pow_le_inv_factorial norm_ex5_2_B_pow
  have hSA : svepSet ex5_2_A = ∅ := svepSet_eq_empty_of_spec_subset_zero hspecA
  have hSAs : svepSet (precomp ℂ ex5_2_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ :=
    svepSet_eq_empty_of_spec_subset_zero (by rw [spec_precomp]; exact hspecA)
  have hSB : svepSet ex5_2_B = ∅ := svepSet_eq_empty_of_spec_subset_zero hspecB
  have hSBs : svepSet (precomp ℂ ex5_2_B : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) = ∅ :=
    svepSet_eq_empty_of_spec_subset_zero (by rw [spec_precomp]; exact hspecB)
  have hinjA : Function.Injective ex5_2_A := by
    intro x y hxy
    ext i
    have hi := congrArg (fun z : L2 ↦ z (2 * i + 1)) hxy
    simp only [ex5_2_A, comp_apply, oddSlotIsometry_apply_odd, diagInv_apply] at hi
    exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast (Nat.succ_ne_zero i))) hi
  have hascA : ascentSpec ex5_2_A = ∅ := by
    ext μ
    simp only [mem_ascentSpec_iff, Set.mem_empty_iff_false, iff_false, not_not]
    by_cases hμ : μ = 0
    · subst hμ; simp only [zero_smul, sub_zero]; exact .of_injective hinjA
    · have hu : IsUnit (ex5_2_A - μ • ContinuousLinearMap.id ℂ L2) := by
        by_contra hnu; exact hμ (Set.mem_singleton_iff.mp (hspecA (mem_spec_iff.mpr hnu)))
      exact .of_injective (isUnit_iff_bijective.mp hu).1
  have hascB : ascentSpec ex5_2_B = {0} := by
    ext μ
    simp only [mem_ascentSpec_iff, Set.mem_singleton_iff]
    constructor
    · intro hna
      by_contra hμ
      have hu : IsUnit (ex5_2_B - μ • ContinuousLinearMap.id ℂ L2) := by
        by_contra hnu; exact hμ (Set.mem_singleton_iff.mp (hspecB (mem_spec_iff.mpr hnu)))
      exact hna (.of_injective (isUnit_iff_bijective.mp hu).1)
    · rintro rfl ⟨n, hn⟩
      simp only [zero_smul, sub_zero] at hn
      have hpow_eq : ∀ k (x : L2), ((ex5_2_B.toLinearMap : Module.End ℂ L2) ^ k) x =
          (ex5_2_B ^ k) x := by
        intro k; induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          rw [pow_succ', _root_.mul_apply_eq_comp]
          change ex5_2_B (((ex5_2_B.toLinearMap : Module.End ℂ L2) ^ k) x) = (ex5_2_B ^ (k + 1)) x
          rw [ih, pow_succ', ContinuousLinearMap.mul_def, comp_apply]
      have hmem : lp.single 2 n (1 : ℂ) ∈
          LinearMap.ker ((ex5_2_B.toLinearMap : Module.End ℂ L2) ^ (n + 1)) := by
        rw [LinearMap.mem_ker, hpow_eq]; exact ex5_2_B_pow_succ_single_eq_zero n
      rw [← hn, LinearMap.mem_ker, hpow_eq] at hmem
      exact ex5_2_B_pow_single_ne_zero n (by rw [hmem]; simp)
  have hinjM : Function.Injective ex5_2_M := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hxy
    have h1 : ex5_2_A x₁ + ex5_2_C y₁ = ex5_2_A x₂ + ex5_2_C y₂ := by
      simpa [ex5_2_M, upperTriangularBlock_apply] using congrArg Prod.fst hxy
    have hy : y₁ = y₂ := by
      ext i
      have hi := congrArg (fun z : L2 ↦ z (2 * i)) h1
      simp only [lp.coeFn_add, Pi.add_apply, ex5_2_A, ex5_2_C, comp_apply,
        oddSlotIsometry_apply_even, evenSlotIsometry_apply_even, zero_add] at hi
      exact hi
    subst hy
    have hx : x₁ = x₂ := hinjA (add_right_cancel h1)
    exact Prod.ext hx rfl
  have hascM : ascentSpec ex5_2_M = ∅ := by
    ext μ
    simp only [mem_ascentSpec_iff, Set.mem_empty_iff_false, iff_false, not_not]
    by_cases hμ : μ = 0
    · subst hμ; simp only [zero_smul, sub_zero]; exact .of_injective hinjM
    · have hnot : μ ∉ spec ex5_2_M := fun hm ↦ by
        rcases spec_upperTriangularBlock_subset ex5_2_A ex5_2_B ex5_2_C hm with hA | hB
        · exact hμ (Set.mem_singleton_iff.mp (hspecA hA))
        · exact hμ (Set.mem_singleton_iff.mp (hspecB hB))
      rw [mem_spec_iff, not_not] at hnot
      exact .of_injective (isUnit_iff_bijective.mp hnot).1
  refine ⟨hascA, hascB, hascM, hSA, hSAs, hSB, hSBs, ?_, ?_, ?_, ?_⟩
  · simp [hascA, hascB]
  · simp [hascA, hascB, hSA, hSAs, hSB, hSBs]
  · simp [hascM, hSA, hSAs, hSB, hSBs]
  · simp [hascA, hascB, hascM, hSA, hSAs, hSB, hSBs]

/-! ### 3. Example 5.3 (`main.tex:1314-1322`) -/

/-- Example 5.3 upper-left block $A$: even-slot isometry on $\ell^2$. -/
def ex5_3_A : L2 →L[ℂ] L2 := evenSlotIsometry
/-- Example 5.3 lower-right block $B = 0$ on $\ell^2$. -/
def ex5_3_B : L2 →L[ℂ] L2 := 0
/-- Example 5.3 upper-right corner $C$: odd-slot isometry on $\ell^2$. -/
def ex5_3_C : L2 →L[ℂ] L2 := oddSlotIsometry
/-- The $2 \times 2$ block operator $M_C$ of Example 5.3. -/
def ex5_3_M : (L2 × L2) →L[ℂ] (L2 × L2) := upperTriangularBlock ex5_3_A ex5_3_B ex5_3_C

private def ex5_3_M_hilbert : WithLp 2 (L2 × L2) →L[ℂ] WithLp 2 (L2 × L2) :=
  (prodWithLp2Equiv L2 L2).symm.conjContinuousAlgEquiv ex5_3_M

private theorem ex5_3_M_hilbert_apply (p : WithLp 2 (L2 × L2)) :
    ex5_3_M_hilbert p =
      WithLp.toLp 2 (evenSlotIsometry (WithLp.ofLp p).1 +
        oddSlotIsometry (WithLp.ofLp p).2, (0 : L2)) := by
  change (prodWithLp2Equiv L2 L2).symm (ex5_3_M (prodWithLp2Equiv L2 L2 p)) = _
  rw [prodWithLp2Equiv_apply, ex5_3_M, upperTriangularBlock_apply, ex5_3_A, ex5_3_B, ex5_3_C,
    zero_apply, prodWithLp2Equiv_symm_apply]

private theorem norm_ex5_3_M_hilbert (p : WithLp 2 (L2 × L2)) :
    ‖ex5_3_M_hilbert p‖ = ‖p‖ := by
  have horth : ⟪evenSlotIsometry (WithLp.ofLp p).1, oddSlotIsometry (WithLp.ofLp p).2⟫_ℂ = 0 := by
    rw [lp.inner_eq_tsum]
    have hzero : (fun n : ℕ ↦
        ⟪evenSlotIsometry (WithLp.ofLp p).1 n, oddSlotIsometry (WithLp.ofLp p).2 n⟫_ℂ) = 0 := by
      funext n
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · simp
      · simp
    rw [hzero]
    exact tsum_zero
  have hsq : ‖ex5_3_M_hilbert p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [ex5_3_M_hilbert_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖evenSlotIsometry (WithLp.ofLp p).1 + oddSlotIsometry (WithLp.ofLp p).2‖ ^ 2 +
      ‖(0 : L2)‖ ^ 2 = ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    simp_rw [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      norm_evenSlotIsometry, norm_oddSlotIsometry]
  nlinarith [norm_nonneg (ex5_3_M_hilbert p), norm_nonneg p]

private theorem not_cofg_ex5_3_M_hilbert : ¬ ex5_3_M_hilbert.range.CoFG := by
  let Q : WithLp 2 (L2 × L2) →L[ℂ] L2 :=
    (ContinuousLinearMap.snd ℂ L2 L2).comp
      (prodWithLp2Equiv L2 L2 : WithLp 2 (L2 × L2) →L[ℂ] L2 × L2)
  refine not_cofg_of_surjective_comp_eq_zero (Q := Q) ?_ ?_
  · intro y
    refine ⟨WithLp.toLp 2 (0, y), ?_⟩
    simp [Q]
  · ext p
    simp [Q, ex5_3_M_hilbert_apply]

/-- Example 5.3 (`main.tex:1314-1322`): $\sigma_{ab}(A) = \sigma_{ab}(M_C) =
\{\lambda : |\lambda| = 1\}$, $\sigma_{ab}(B) = \{0\}$, $S(A^*) \cap \sigma_D(B) = \emptyset$,
refuting both $(\sigma_{ab}(A) \cup \sigma_{ab}(B)) \setminus \sigma_{ab}(M_C) \subseteq
S(A^*) \cap \sigma_D(B)$ and equation (13). -/
theorem example5_3 :
    upperSemiBrowderSpec ex5_3_A = Metric.sphere (0 : ℂ) 1 ∧
      upperSemiBrowderSpec ex5_3_B = {0} ∧
      upperSemiBrowderSpec ex5_3_M = Metric.sphere (0 : ℂ) 1 ∧
      svepSet (precomp ℂ ex5_3_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
        drazinSpec ex5_3_B = ∅ ∧
      upperSemiBrowderSpec ex5_3_M ≠
        upperSemiBrowderSpec ex5_3_A ∪ upperSemiBrowderSpec ex5_3_B ∧
      ¬ ((upperSemiBrowderSpec ex5_3_A ∪ upperSemiBrowderSpec ex5_3_B) \
          upperSemiBrowderSpec ex5_3_M ⊆
        svepSet (precomp ℂ ex5_3_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
          drazinSpec ex5_3_B) ∧
      (upperSemiBrowderSpec ex5_3_A ∪ upperSemiBrowderSpec ex5_3_B) ∪
          (svepSet (precomp ℂ ex5_3_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
            drazinSpec ex5_3_B) ≠
        upperSemiBrowderSpec ex5_3_M ∪
          (svepSet (precomp ℂ ex5_3_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
            drazinSpec ex5_3_B) := by
  have hA : upperSemiBrowderSpec ex5_3_A = Metric.sphere (0 : ℂ) 1 :=
    (isometry_left_spectra_eq_sphere norm_evenSlotIsometry not_cofg_evenSlotIsometry).2.2.2.2.2.2.1
  have hM_eq : ex5_3_M = (prodWithLp2Equiv L2 L2).conjContinuousAlgEquiv ex5_3_M_hilbert := by
    ext ⟨x, y⟩ <;> simp [ex5_3_M_hilbert, ContinuousLinearEquiv.conjContinuousAlgEquiv]
  have hM : upperSemiBrowderSpec ex5_3_M = Metric.sphere (0 : ℂ) 1 := by
    rw [hM_eq, upperSemiBrowderSpec_conjContinuousAlgEquiv]
    exact (isometry_left_spectra_eq_sphere
      norm_ex5_3_M_hilbert not_cofg_ex5_3_M_hilbert).2.2.2.2.2.2.1
  have hB : upperSemiBrowderSpec ex5_3_B = {0} := by
    refine Set.Subset.antisymm
      ((upperSemiBrowderSpec_subset_browderSpec _).trans
        ((browderSpec_subset_spec _).trans spec_zero_subset))
      (Set.singleton_subset_iff.mpr ?_)
    exact upperSemiWeylSpec_subset_upperSemiBrowderSpec _
      (upperSemiFredholmSpec_subset_upperSemiWeylSpec _
        (katoSpec_subset_upperSemiFredholmSpec _ zero_mem_katoSpec_zero_L2))
  have hinter :
      svepSet (precomp ℂ ex5_3_A : StrongDual ℂ L2 →L[ℂ] StrongDual ℂ L2) ∩
        drazinSpec ex5_3_B = ∅ := by
    rw [ex5_3_B, drazinSpec_zero, Set.inter_empty]
  have h0ns : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) 1 := by simp
  refine ⟨hA, hB, hM, hinter, ?_, ?_, ?_⟩
  · intro heq
    have : (0 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [← hM, heq, hB]; exact Or.inr rfl
    exact h0ns this
  · intro hsub
    have h0mem : (0 : ℂ) ∈ (upperSemiBrowderSpec ex5_3_A ∪ upperSemiBrowderSpec ex5_3_B) \
        upperSemiBrowderSpec ex5_3_M := by
      rw [hB, hM]; exact ⟨Or.inr rfl, h0ns⟩
    have := hsub h0mem
    rw [hinter] at this
    exact this
  · rw [hinter, Set.union_empty, Set.union_empty, hA, hB, hM]
    intro heq
    have : (0 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := heq ▸ Or.inr rfl
    exact h0ns this

end

end Papers.arxiv_0906_5055
