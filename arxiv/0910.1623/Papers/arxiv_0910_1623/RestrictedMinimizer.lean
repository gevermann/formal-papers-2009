module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Lu, Namrata Vaswani, "Modified Basis
   Pursuit Denoising(MODIFIED-BPDN) for Noisy Compressive Sensing with Partially Known Support",
   arXiv:0910.1623 (v1), https://arxiv.org/abs/0910.1623. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0910_1623.Setup

/-!
# Modified-BPDN Objective, Genie-Aided Least Squares, Subgradients, and Support-Restricted Bounds

This module formalizes the Modified Basis Pursuit Denoising (Modified-BPDN) convex objective
$L(b) = \frac{1}{2}\|y - A b\|_2^2 + \gamma \|b_{T^c}\|_1$ over any `[RCLike 𝕜]` (`ℝ` or `ℂ`),
global and support-restricted minimizers, strong convexity and existence/uniqueness of the
support-restricted minimizer $\tilde{b}$ on $N_e = T \cup \Delta$, the genie-aided least-squares
estimate $c = [c_{N_e}^H \ \mathbf{0}_{N_e^c}^H]^H$ with
$c_{N_e} = (A_{N_e}^H A_{N_e})^{-1} A_{N_e}^H y$ and its $\ell_\infty$ and $\ell_2$ estimation
error bounds with respect to the true signal $x$, the subgradient set $\partial(\|b_{T^c}\|_1)$,
the necessary and sufficient block-subgradient optimality characterization of $\tilde{b}$, and the
computable and RIP-based $\ell_\infty$ and $\ell_2$ bounds on $\|\tilde{b} - c\|$.

## Main declarations

- **Modified-BPDN objective and global / support-restricted minimizers**:
  `Papers.arxiv_0910_1623.modBpdnObj`, `Papers.arxiv_0910_1623.IsModBpdnGlobalMin`,
  `Papers.arxiv_0910_1623.IsUniqueModBpdnGlobalMin`,
  `Papers.arxiv_0910_1623.IsModBpdnSupportMin`,
  `Papers.arxiv_0910_1623.IsUniqueModBpdnSupportMin`,
  `Papers.arxiv_0910_1623.modBpdnObj_midpoint_add_le`,
  `Papers.arxiv_0910_1623.isModBpdnSupportMin_unique`,
  `Papers.arxiv_0910_1623.exists_isModBpdnSupportMin`,
  `Papers.arxiv_0910_1623.existsUnique_isModBpdnSupportMin`,
  `Papers.arxiv_0910_1623.restrictedModBpdnMin`.
- **Genie-aided least-squares estimate and estimation error bounds**:
  `Papers.arxiv_0910_1623.genieLSOn`, `Papers.arxiv_0910_1623.genieLS`,
  `Papers.arxiv_0910_1623.gramSubmatrix_mulVec_genieLSOn`,
  `Papers.arxiv_0910_1623.colSubmatrix_conjTranspose_mulVec_sub_genieLS`,
  `Papers.arxiv_0910_1623.conjTranspose_mulVec_sub_genieLS_apply_of_mem`,
  `Papers.arxiv_0910_1623.dotProduct_star_sub_genieLS_mulVec_eq_zero`,
  `Papers.arxiv_0910_1623.reducedSupportObj`,
  `Papers.arxiv_0910_1623.modBpdnObj_eq_reducedSupportObj_add`,
  `Papers.arxiv_0910_1623.genieLSOn_noisyMeasurement_sub_vecSub`,
  `Papers.arxiv_0910_1623.genieLS_noisyMeasurement_sub`,
  `Papers.arxiv_0910_1623.norm_genieLS_sub_le`,
  `Papers.arxiv_0910_1623.norm_toLp2_genieLS_sub_le`,
  `Papers.arxiv_0910_1623.norm_toLp2_genieLS_sub_le_of_rip`.
- **Subgradient set $\partial(\|b_{T^c}\|_1)$ and support-restricted minimizer bounds**:
  `Papers.arxiv_0910_1623.subgradL1Compl`,
  `Papers.arxiv_0910_1623.norm_vecSub_le_one_of_mem_subgradL1Compl`,
  `Papers.arxiv_0910_1623.norm_vecSub_eq_one_of_mem_subgradL1Compl`,
  `Papers.arxiv_0910_1623.lemma1_subgrad_norm_eq_one_false_of_zero_unknown`,
  `Papers.arxiv_0910_1623.re_dotProduct_star_sub_le_vecL1NormCompl_sub_of_mem_subgradL1Compl`,
  `Papers.arxiv_0910_1623.isModBpdnSupportMin_iff_exists_subgrad_gram_eq`,
  `Papers.arxiv_0910_1623.lemma1_unique_support_min_iff_block_subgrad`,
  `Papers.arxiv_0910_1623.lemma1_exists_subgrad_and_mulVec_sub_eq`,
  `Papers.arxiv_0910_1623.modBpdnLInfFactor`,
  `Papers.arxiv_0910_1623.lemma1_lInf_bound_factor`,
  `Papers.arxiv_0910_1623.lemma1_lInf_bound`,
  `Papers.arxiv_0910_1623.modBpdnL2MatrixFactor`,
  `Papers.arxiv_0910_1623.lemma1_l2_computable_bound`,
  `Papers.arxiv_0910_1623.lemma1_l2_computable_bound_factor`,
  `Papers.arxiv_0910_1623.modBpdnL2MatrixFactor_le_rip`,
  `Papers.arxiv_0910_1623.lemma1_l2_rip_bound`.

## Source correspondence

Corresponds to `ModifiedBPDN.tex`:
- Section II-A and Section II-B (lines 46–66, equations (2)–(5)): `modBpdnObj`,
  `IsModBpdnGlobalMin`, `IsUniqueModBpdnGlobalMin`, `IsModBpdnSupportMin`,
  `IsUniqueModBpdnSupportMin`, `existsUnique_isModBpdnSupportMin`, `restrictedModBpdnMin`,
  `genieLSOn`, `genieLS`, `norm_genieLS_sub_le`, `norm_toLp2_genieLS_sub_le`,
  `norm_toLp2_genieLS_sub_le_of_rip`.
- Section II-B (lines 67–93, Lemma 1 and equation (6)) and Appendix A (lines 216–255,
  equations (14)–(16)): `reducedSupportObj`, `modBpdnObj_eq_reducedSupportObj_add`,
  `subgradL1Compl`, `isModBpdnSupportMin_iff_exists_subgrad_gram_eq`,
  `lemma1_unique_support_min_iff_block_subgrad`, `lemma1_exists_subgrad_and_mulVec_sub_eq`,
  `modBpdnLInfFactor`, `lemma1_lInf_bound_factor`, `lemma1_lInf_bound`,
  `modBpdnL2MatrixFactor`, `lemma1_l2_computable_bound`, `lemma1_l2_computable_bound_factor`,
  `modBpdnL2MatrixFactor_le_rip`, `lemma1_l2_rip_bound`.

## Formalization notes

In `ModifiedBPDN.tex` (arXiv:0910.1623v1), Lemma 1 part 1 (line 78) and Appendix A (line 253)
state $\|g_\Delta\|_\infty = 1$ for a subgradient $g \in \partial(\|\tilde{b}_{T^c}\|_1)$ in the
block optimality condition. When $\tilde{b}_\Delta = 0$ (for example $y = 0$, $\gamma > 0$),
the unique subgradient component on $\Delta$ satisfying the Lemma 1 block identity is
$g_\Delta = 0$, so $\|g_\Delta\|_\infty = 0 \ne 1$; this is proved in
`lemma1_subgrad_norm_eq_one_false_of_zero_unknown`. The sharp inequality
$\|g_\Delta\|_\infty \le 1$ (`norm_vecSub_le_one_of_mem_subgradL1Compl`) holds unconditionally
and suffices for all downstream error bounds in Lemma 1, Lemma 2, and Theorem 1, while equality
$\|g_\Delta\|_\infty = 1$ holds whenever $\tilde{b}_\Delta \ne 0$
(`norm_vecSub_eq_one_of_mem_subgradL1Compl`). In addition, `lemma1_l2_rip_bound` makes explicit
the RIP/ROC positivity hypotheses $\delta_{|T|} < 1$ and
$1 - \delta_{|\Delta|} - \theta_{|T|,|\Delta|}^2 / (1 - \delta_{|T|}) > 0$, together with the
standing convexity guard $\gamma \ge 0$. See `Papers/arxiv_0910_1623/README.md`
(`## Formalization Notes`).
-/

public section

open scoped Matrix Matrix.Norms.Operator NNReal ENNReal

namespace Papers.arxiv_0910_1623

/-! ### 1. Modified-BPDN Objective and Support-Restricted / Global Minimizers -/

section ObjectiveAndMinimizers

variable {𝕜 I J : Type*} [RCLike 𝕜]

/-- Modified-BPDN objective function
$L(b) = \frac{1}{2}\|y - A b\|_2^2 + \gamma \|b_{T^c}\|_1$ penalizing the squared Euclidean
measurement residual and the $\ell_1$ norm outside the known support estimate $T$. -/
noncomputable def modBpdnObj [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) (γ : ℝ) (y : I → 𝕜) (b : J → 𝕜) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - A *ᵥ b)‖ ^ 2 + γ * vecL1NormCompl T b

/-- Definitional unfolding of `modBpdnObj`. -/
lemma modBpdnObj_def [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) (γ : ℝ) (y : I → 𝕜) (b : J → 𝕜) :
    modBpdnObj A T γ y b =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - A *ᵥ b)‖ ^ 2 + γ * vecL1NormCompl T b := by
  unfold modBpdnObj; rfl

/-- When $\gamma \ge 0$, the Modified-BPDN objective $L(b)$ is nonnegative. -/
lemma modBpdnObj_nonneg [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) {γ : ℝ} (hγ : 0 ≤ γ) (y : I → 𝕜) (b : J → 𝕜) :
    0 ≤ modBpdnObj A T γ y b := by
  rw [modBpdnObj_def]
  exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg hγ (vecL1NormCompl_nonneg T b))

/-- Global minimizer predicate for the Modified-BPDN program:
$L(\hat{b}) \le L(b)$ for every $b \in \mathbb{K}^J$. -/
def IsModBpdnGlobalMin [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) (γ : ℝ) (y : I → 𝕜) (bHat : J → 𝕜) : Prop :=
  ∀ b : J → 𝕜, modBpdnObj A T γ y bHat ≤ modBpdnObj A T γ y b

/-- Definitional unfolding of `IsModBpdnGlobalMin`. -/
lemma isModBpdnGlobalMin_def [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) (γ : ℝ) (y : I → 𝕜) (bHat : J → 𝕜) :
    IsModBpdnGlobalMin A T γ y bHat =
      (∀ b : J → 𝕜, modBpdnObj A T γ y bHat ≤ modBpdnObj A T γ y b) := by
  unfold IsModBpdnGlobalMin; rfl

@[simp, grind =] lemma isModBpdnGlobalMin_iff [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T : Finset J} {γ : ℝ} {y : I → 𝕜} {bHat : J → 𝕜} :
    IsModBpdnGlobalMin A T γ y bHat ↔
      ∀ b : J → 𝕜, modBpdnObj A T γ y bHat ≤ modBpdnObj A T γ y b := Iff.rfl

/-- Unique global minimizer predicate for the Modified-BPDN program. -/
def IsUniqueModBpdnGlobalMin [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) (γ : ℝ) (y : I → 𝕜) (bHat : J → 𝕜) : Prop :=
  IsModBpdnGlobalMin A T γ y bHat ∧ ∀ b : J → 𝕜, IsModBpdnGlobalMin A T γ y b → b = bHat

/-- Definitional unfolding of `IsUniqueModBpdnGlobalMin`. -/
lemma isUniqueModBpdnGlobalMin_def [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) (γ : ℝ) (y : I → 𝕜) (bHat : J → 𝕜) :
    IsUniqueModBpdnGlobalMin A T γ y bHat =
      (IsModBpdnGlobalMin A T γ y bHat ∧
        ∀ b : J → 𝕜, IsModBpdnGlobalMin A T γ y b → b = bHat) := by
  unfold IsUniqueModBpdnGlobalMin; rfl

@[simp, grind =] lemma isUniqueModBpdnGlobalMin_iff [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T : Finset J} {γ : ℝ} {y : I → 𝕜} {bHat : J → 𝕜} :
    IsUniqueModBpdnGlobalMin A T γ y bHat ↔
      IsModBpdnGlobalMin A T γ y bHat ∧
        ∀ b : J → 𝕜, IsModBpdnGlobalMin A T γ y b → b = bHat := Iff.rfl

/-- Support-restricted minimizer predicate for the Modified-BPDN objective $L(b)$ over all vectors
$b \in \mathbb{K}^J$ supported on $N_e$. -/
def IsModBpdnSupportMin [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Ne : Finset J) (γ : ℝ) (y : I → 𝕜) (bTilde : J → 𝕜) : Prop :=
  (∀ j ∉ Ne, bTilde j = 0) ∧
    ∀ b : J → 𝕜, (∀ j ∉ Ne, b j = 0) → modBpdnObj A T γ y bTilde ≤ modBpdnObj A T γ y b

/-- Definitional unfolding of `IsModBpdnSupportMin`. -/
lemma isModBpdnSupportMin_def [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Ne : Finset J) (γ : ℝ) (y : I → 𝕜) (bTilde : J → 𝕜) :
    IsModBpdnSupportMin A T Ne γ y bTilde =
      ((∀ j ∉ Ne, bTilde j = 0) ∧ ∀ b : J → 𝕜, (∀ j ∉ Ne, b j = 0) →
        modBpdnObj A T γ y bTilde ≤ modBpdnObj A T γ y b) := by unfold IsModBpdnSupportMin; rfl

@[simp, grind =] lemma isModBpdnSupportMin_iff [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Ne : Finset J} {γ : ℝ} {y : I → 𝕜} {bTilde : J → 𝕜} :
    IsModBpdnSupportMin A T Ne γ y bTilde ↔
      (∀ j ∉ Ne, bTilde j = 0) ∧ ∀ b : J → 𝕜, (∀ j ∉ Ne, b j = 0) →
        modBpdnObj A T γ y bTilde ≤ modBpdnObj A T γ y b := Iff.rfl

/-- Unique support-restricted minimizer predicate for the Modified-BPDN objective $L(b)$ over
vectors supported on $N_e$. -/
def IsUniqueModBpdnSupportMin [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Ne : Finset J) (γ : ℝ) (y : I → 𝕜) (bTilde : J → 𝕜) : Prop :=
  IsModBpdnSupportMin A T Ne γ y bTilde ∧
    ∀ b : J → 𝕜, IsModBpdnSupportMin A T Ne γ y b → b = bTilde

/-- Definitional unfolding of `IsUniqueModBpdnSupportMin`. -/
lemma isUniqueModBpdnSupportMin_def [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Ne : Finset J) (γ : ℝ) (y : I → 𝕜) (bTilde : J → 𝕜) :
    IsUniqueModBpdnSupportMin A T Ne γ y bTilde =
      (IsModBpdnSupportMin A T Ne γ y bTilde ∧
        ∀ b : J → 𝕜, IsModBpdnSupportMin A T Ne γ y b → b = bTilde) := by
  unfold IsUniqueModBpdnSupportMin; rfl

@[simp, grind =] lemma isUniqueModBpdnSupportMin_iff [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Ne : Finset J} {γ : ℝ} {y : I → 𝕜} {bTilde : J → 𝕜} :
    IsUniqueModBpdnSupportMin A T Ne γ y bTilde ↔
      IsModBpdnSupportMin A T Ne γ y bTilde ∧
        ∀ b : J → 𝕜, IsModBpdnSupportMin A T Ne γ y b → b = bTilde := Iff.rfl

/-- Any global minimizer of $L(b)$ supported on $N_e$ is a support-restricted minimizer on $N_e$.
-/
theorem IsModBpdnGlobalMin.isModBpdnSupportMin [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Ne : Finset J} {γ : ℝ} {y : I → 𝕜} {bHat : J → 𝕜}
    (hmin : IsModBpdnGlobalMin A T γ y bHat) (hsupp : ∀ j ∉ Ne, bHat j = 0) :
    IsModBpdnSupportMin A T Ne γ y bHat :=
  ⟨hsupp, fun b _ ↦ hmin b⟩

/-- Any unique global minimizer of $L(b)$ supported on $N_e$ is a support-restricted minimizer on
$N_e$. -/
theorem IsUniqueModBpdnGlobalMin.isModBpdnSupportMin [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Ne : Finset J} {γ : ℝ} {y : I → 𝕜} {bHat : J → 𝕜}
    (hmin : IsUniqueModBpdnGlobalMin A T γ y bHat) (hsupp : ∀ j ∉ Ne, bHat j = 0) :
    IsModBpdnSupportMin A T Ne γ y bHat :=
  hmin.1.isModBpdnSupportMin hsupp

private lemma norm_half_rclike : ‖(1 / 2 : 𝕜)‖ = (1 / 2 : ℝ) := by
  have h : (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) := by push_cast; rfl
  rw [h, RCLike.norm_ofReal, abs_of_pos (by norm_num)]

private lemma vecL1NormCompl_midpoint_le [Fintype J] [DecidableEq J]
    (T : Finset J) (b₁ b₂ : J → 𝕜) :
    vecL1NormCompl T ((1 / 2 : 𝕜) • (b₁ + b₂)) ≤
      (1 / 2 : ℝ) * vecL1NormCompl T b₁ + (1 / 2 : ℝ) * vecL1NormCompl T b₂ := by
  rw [vecL1NormCompl_smul, norm_half_rclike, ← mul_add]
  exact mul_le_mul_of_nonneg_left (vecL1NormCompl_add_le T b₁ b₂) (by norm_num)

private lemma norm_toLp2_residual_midpoint_identity [Fintype I] [Fintype J]
    (A : Matrix I J 𝕜) (y : I → 𝕜) (b₁ b₂ : J → 𝕜) :
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - A *ᵥ ((1 / 2 : 𝕜) • (b₁ + b₂)))‖ ^ 2 +
        (1 / 8 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (b₁ - b₂))‖ ^ 2 =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - A *ᵥ b₁)‖ ^ 2) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - A *ᵥ b₂)‖ ^ 2) := by
  set u₁ : I → 𝕜 := y - A *ᵥ b₁
  set u₂ : I → 𝕜 := y - A *ᵥ b₂
  have hmid : y - A *ᵥ ((1 / 2 : 𝕜) • (b₁ + b₂)) = (1 / 2 : 𝕜) • (u₁ + u₂) := by
    dsimp only [u₁, u₂]; rw [Matrix.mulVec_smul, Matrix.mulVec_add]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdiff : A *ᵥ (b₁ - b₂) = -(u₁ - u₂) := by dsimp only [u₁, u₂]; rw [Matrix.mulVec_sub]; abel
  have hsmul : ‖WithLp.toLp 2 ((1 / 2 : 𝕜) • (u₁ + u₂))‖ =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (u₁ + u₂)‖ := by
    change ‖(1 / 2 : 𝕜) • WithLp.toLp 2 (u₁ + u₂)‖ = _; rw [norm_smul, norm_half_rclike]
  have hneg : ‖WithLp.toLp 2 (-(u₁ - u₂))‖ = ‖WithLp.toLp 2 (u₁ - u₂)‖ :=
    norm_neg (WithLp.toLp 2 (u₁ - u₂))
  rw [hmid, hdiff, hsmul, hneg, mul_pow, norm_toLp2_add_sq u₁ u₂, norm_toLp2_sub_sq u₁ u₂]
  ring

/-- Midpoint strong-convexity inequality for the Modified-BPDN objective $L(b)$ when $\gamma \ge 0$:
$L(\frac{1}{2}(b_1 + b_2)) + \frac{1}{8}\|A(b_1 - b_2)\|_2^2 \le \frac{1}{2} L(b_1) + \frac{1}{2}
L(b_2)$. -/
theorem modBpdnObj_midpoint_add_le [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) {γ : ℝ} (hγ : 0 ≤ γ) (y : I → 𝕜) (b₁ b₂ : J → 𝕜) :
    modBpdnObj A T γ y ((1 / 2 : 𝕜) • (b₁ + b₂)) +
        (1 / 8 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (b₁ - b₂))‖ ^ 2 ≤
      (1 / 2 : ℝ) * modBpdnObj A T γ y b₁ + (1 / 2 : ℝ) * modBpdnObj A T γ y b₂ := by
  have hquad := norm_toLp2_residual_midpoint_identity A y b₁ b₂
  have hl1 := mul_le_mul_of_nonneg_left (vecL1NormCompl_midpoint_le T b₁ b₂) hγ
  simp only [modBpdnObj_def]; linarith

/-- Support-restricted midpoint strong-convexity inequality on $N_e$: for $b_1, b_2$ supported on
$N_e$ and $\gamma \ge 0$,
$L(\frac{1}{2}(b_1 + b_2)) + \frac{1}{8}\|A_{N_e}((b_1)_{N_e} - (b_2)_{N_e})\|_2^2 \le
\frac{1}{2} L(b_1) + \frac{1}{2} L(b_2)$. -/
theorem modBpdnObj_midpoint_add_colSubmatrix_le [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Ne : Finset J) {γ : ℝ} (hγ : 0 ≤ γ) (y : I → 𝕜)
    {b₁ b₂ : J → 𝕜} (hb₁ : ∀ j ∉ Ne, b₁ j = 0) (hb₂ : ∀ j ∉ Ne, b₂ j = 0) :
    modBpdnObj A T γ y ((1 / 2 : 𝕜) • (b₁ + b₂)) +
        (1 / 8 : ℝ) * ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ (vecSub Ne b₁ - vecSub Ne b₂))‖ ^ 2 ≤
      (1 / 2 : ℝ) * modBpdnObj A T γ y b₁ + (1 / 2 : ℝ) * modBpdnObj A T γ y b₂ := by
  have hsub : ∀ j ∉ Ne, (b₁ - b₂) j = 0 := fun j hj ↦ by simp [hb₁ j hj, hb₂ j hj]
  rw [← vecSub_sub, ← mulVec_eq_colSubmatrix_mulVec A hsub]
  exact modBpdnObj_midpoint_add_le A T hγ y b₁ b₂

/-- Strict-convexity uniqueness of the support-restricted minimizer: when $A_{N_e}$ has full column
rank and $\gamma \ge 0$, any two minimizers of $L(b)$ over vectors supported on $N_e$ are equal. -/
theorem isModBpdnSupportMin_unique [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Ne : Finset J} {γ : ℝ} {y : I → 𝕜} {b₁ b₂ : J → 𝕜}
    (hfull : HasFullColRank A Ne) (hγ : 0 ≤ γ)
    (hb₁ : IsModBpdnSupportMin A T Ne γ y b₁) (hb₂ : IsModBpdnSupportMin A T Ne γ y b₂) :
    b₁ = b₂ := by
  have hmid_supp : ∀ j ∉ Ne, ((1 / 2 : 𝕜) • (b₁ + b₂)) j = 0 := fun j hj ↦ by
    simp [hb₁.1 j hj, hb₂.1 j hj]
  have hle₁ := hb₁.2 _ hmid_supp
  have hle₂ := hb₂.2 _ hmid_supp
  have hsc := modBpdnObj_midpoint_add_colSubmatrix_le A T Ne hγ y hb₁.1 hb₂.1
  have hsq_zero :
      ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ (vecSub Ne b₁ - vecSub Ne b₂))‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ (vecSub Ne b₁ - vecSub Ne b₂))‖]
  have h0 : colSubmatrix A Ne *ᵥ (vecSub Ne b₁ - vecSub Ne b₂) = 0 :=
    congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
  rw [Matrix.mulVec_sub, sub_eq_zero] at h0
  have hsub_eq : vecSub Ne b₁ = vecSub Ne b₂ := (hasFullColRank_iff.mp hfull) h0
  rw [← vecExtend_vecSub_eq_self hb₁.1, ← vecExtend_vecSub_eq_self hb₂.1, hsub_eq]

/-- When $A_{N_e}$ has full column rank and $\gamma \ge 0$, every support-restricted minimizer of
$L(b)$ on $N_e$ is automatically the unique support-restricted minimizer. -/
theorem isUniqueModBpdnSupportMin_iff_isModBpdnSupportMin [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Ne : Finset J} {γ : ℝ} {y : I → 𝕜} {bTilde : J → 𝕜}
    (hfull : HasFullColRank A Ne) (hγ : 0 ≤ γ) :
    IsUniqueModBpdnSupportMin A T Ne γ y bTilde ↔ IsModBpdnSupportMin A T Ne γ y bTilde :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hb ↦ isModBpdnSupportMin_unique hfull hγ hb h⟩⟩

private lemma continuous_sum {X α M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset α) {f : α → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_modBpdnObj_vecExtend [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Ne : Finset J) (γ : ℝ) (y : I → 𝕜) :
    Continuous (fun u : Ne → 𝕜 ↦ modBpdnObj A T γ y (vecExtend Ne u)) := by
  have hvec : Continuous (vecExtend Ne : (Ne → 𝕜) → (J → 𝕜)) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j ∈ Ne
    · simpa only [vecExtend_apply_of_mem _ hj] using continuous_apply (⟨j, hj⟩ : Ne)
    · simpa only [vecExtend_apply_of_notMem _ hj] using continuous_const
  have hquad : Continuous (fun b : J → 𝕜 ↦ ‖WithLp.toLp 2 (y - A *ᵥ b)‖ ^ 2) := by
    have hrew : (fun b : J → 𝕜 ↦ ‖WithLp.toLp 2 (y - A *ᵥ b)‖ ^ 2) =
        fun b : J → 𝕜 ↦ ∑ i : I, ‖y i - ∑ j : J, A i j * b j‖ ^ 2 := by
      ext b
      simpa [Matrix.mulVec, dotProduct] using
        (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (y - A *ᵥ b)))
    rw [hrew]
    refine continuous_sum Finset.univ fun i _ ↦ Continuous.pow ?_ 2
    exact (continuous_const.sub (continuous_sum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j))).norm
  have hl1 : Continuous (fun b : J → 𝕜 ↦ vecL1NormCompl T b) := by
    have hrew : (fun b : J → 𝕜 ↦ vecL1NormCompl T b) = fun b : J → 𝕜 ↦ ∑ j ∈ Tᶜ, ‖b j‖ := by
      ext b; exact vecL1NormCompl_eq_sum T b
    rw [hrew]
    exact continuous_sum Tᶜ fun j _ ↦ (continuous_apply j).norm
  have hobj : (fun b : J → 𝕜 ↦ modBpdnObj A T γ y b) =
      fun b : J → 𝕜 ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - A *ᵥ b)‖ ^ 2 +
        γ * vecL1NormCompl T b := by
    ext b; exact modBpdnObj_def A T γ y b
  change Continuous ((fun b : J → 𝕜 ↦ modBpdnObj A T γ y b) ∘ vecExtend Ne)
  rw [hobj]
  exact ((continuous_const.mul hquad).add (continuous_const.mul hl1)).comp hvec

private lemma norm_le_norm_toLp2 {K : Type*} [Fintype K] (u : K → 𝕜) :
    ‖u‖ ≤ ‖WithLp.toLp 2 u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ PiLp.norm_apply_le (WithLp.toLp 2 u) k

/-- Existence of a support-restricted minimizer of $L(b)$ on $N_e$ when $A_{N_e}$ has full column
rank and $\gamma \ge 0$. -/
theorem exists_isModBpdnSupportMin [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} (T : Finset J) {Ne : Finset J} {γ : ℝ} (y : I → 𝕜)
    (hfull : HasFullColRank A Ne) (hγ : 0 ≤ γ) :
    ∃ bTilde : J → 𝕜, IsModBpdnSupportMin A T Ne γ y bTilde := by
  classical
  set f : (Ne → 𝕜) → ℝ := fun u ↦ modBpdnObj A T γ y (vecExtend Ne u)
  set P : Matrix Ne I 𝕜 := (gramSubmatrix A Ne)⁻¹ * (colSubmatrix A Ne)ᴴ
  set R : ℝ := Matrix.l2OpNorm P * (2 * ‖WithLp.toLp 2 y‖)
  have hR_nonneg : 0 ≤ R :=
    mul_nonneg (Matrix.l2OpNorm_nonneg P) (mul_nonneg zero_le_two (norm_nonneg _))
  have h0_mem : (0 : Ne → 𝕜) ∈ Metric.closedBall (0 : Ne → 𝕜) R :=
    Metric.mem_closedBall_self hR_nonneg
  obtain ⟨u₀, _, hu₀_min⟩ :=
    (isCompact_closedBall (0 : Ne → 𝕜) R).exists_isMinOn ⟨0, h0_mem⟩
      (continuous_modBpdnObj_vecExtend A T Ne γ y).continuousOn
  have hcoerc : ∀ u : Ne → 𝕜, f u ≤ f 0 → u ∈ Metric.closedBall (0 : Ne → 𝕜) R := by
    intro u hfu
    have hf0 : f 0 = (1 / 2 : ℝ) * ‖WithLp.toLp 2 y‖ ^ 2 := by simp [f, modBpdnObj_def]
    have hfu_ge : (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - colSubmatrix A Ne *ᵥ u)‖ ^ 2 ≤ f u := by
      dsimp only [f]; rw [modBpdnObj_def, mulVec_vecExtend]
      linarith [mul_nonneg hγ (vecL1NormCompl_nonneg T (vecExtend Ne u))]
    have hres_norm : ‖WithLp.toLp 2 (y - colSubmatrix A Ne *ᵥ u)‖ ≤ ‖WithLp.toLp 2 y‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have hAu_norm : ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ u)‖ ≤ 2 * ‖WithLp.toLp 2 y‖ := by
      have hdecomp : colSubmatrix A Ne *ᵥ u = y - (y - colSubmatrix A Ne *ᵥ u) := by abel
      have htri : ‖WithLp.toLp 2 (y - (y - colSubmatrix A Ne *ᵥ u))‖ ≤
          ‖WithLp.toLp 2 y‖ + ‖WithLp.toLp 2 (y - colSubmatrix A Ne *ᵥ u)‖ :=
        norm_sub_le (WithLp.toLp 2 y) (WithLp.toLp 2 (y - colSubmatrix A Ne *ᵥ u))
      rw [hdecomp]; linarith
    have hPu : P *ᵥ (colSubmatrix A Ne *ᵥ u) = u := by
      dsimp only [P]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← gramSubmatrix_def,
        inv_mul_gramSubmatrix hfull, Matrix.one_mulVec]
    have hu_norm : ‖u‖ ≤ R := calc ‖u‖
      _ ≤ ‖WithLp.toLp 2 u‖ := norm_le_norm_toLp2 u
      _ = ‖WithLp.toLp 2 (P *ᵥ (colSubmatrix A Ne *ᵥ u))‖ := by rw [hPu]
      _ ≤ Matrix.l2OpNorm P * ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ u)‖ :=
          norm_toLp2_mulVec_le_l2OpNorm P _
      _ ≤ Matrix.l2OpNorm P * (2 * ‖WithLp.toLp 2 y‖) :=
          mul_le_mul_of_nonneg_left hAu_norm (Matrix.l2OpNorm_nonneg P)
    simpa [Metric.mem_closedBall, dist_zero_right] using hu_norm
  refine ⟨vecExtend Ne u₀, vecExtend_eq_zero_of_notMem Ne u₀, fun b hb ↦ ?_⟩
  rw [← vecExtend_vecSub_eq_self hb]
  change f u₀ ≤ f (vecSub Ne b)
  by_cases hle : f (vecSub Ne b) ≤ f 0
  · exact isMinOn_iff.mp hu₀_min (vecSub Ne b) (hcoerc (vecSub Ne b) hle)
  · push Not at hle; exact (isMinOn_iff.mp hu₀_min 0 h0_mem).trans hle.le

/-- Existence and uniqueness of the support-restricted minimizer $\tilde{b}$ of $L(b)$ over all
vectors supported on $N_e$ when $A_{N_e}$ has full column rank and $\gamma \ge 0$. -/
theorem existsUnique_isModBpdnSupportMin [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} (T : Finset J) {Ne : Finset J} {γ : ℝ} (y : I → 𝕜)
    (hfull : HasFullColRank A Ne) (hγ : 0 ≤ γ) :
    ∃! bTilde : J → 𝕜, IsModBpdnSupportMin A T Ne γ y bTilde := by
  obtain ⟨bTilde, hbTilde⟩ := exists_isModBpdnSupportMin T y hfull hγ
  exact ⟨bTilde, hbTilde, fun b hb ↦ isModBpdnSupportMin_unique hfull hγ hb hbTilde⟩

/-- Canonical support-restricted minimizer $\tilde{b}$ of $L(b)$ over all vectors supported on
$N_e$ (defaulting to $0$ outside the domain where a support-restricted minimizer exists). -/
noncomputable def restrictedModBpdnMin [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Ne : Finset J) (γ : ℝ) (y : I → 𝕜) : J → 𝕜 := by
  classical
  exact if h : ∃ bTilde : J → 𝕜, IsModBpdnSupportMin A T Ne γ y bTilde then
    Classical.choose h
  else 0

/-- Definitional unfolding of `restrictedModBpdnMin`. -/
lemma restrictedModBpdnMin_def [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Ne : Finset J) (γ : ℝ) (y : I → 𝕜) :
    restrictedModBpdnMin A T Ne γ y =
      (by classical exact
        if h : ∃ bTilde : J → 𝕜, IsModBpdnSupportMin A T Ne γ y bTilde then
          Classical.choose h
        else 0) := by
  unfold restrictedModBpdnMin; rfl

/-- When $A_{N_e}$ has full column rank and $\gamma \ge 0$, `restrictedModBpdnMin` is a
support-restricted minimizer of $L(b)$ on $N_e$. -/
theorem restrictedModBpdnMin_isModBpdnSupportMin [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} (T : Finset J) {Ne : Finset J} {γ : ℝ} (y : I → 𝕜)
    (hfull : HasFullColRank A Ne) (hγ : 0 ≤ γ) :
    IsModBpdnSupportMin A T Ne γ y (restrictedModBpdnMin A T Ne γ y) := by
  rw [restrictedModBpdnMin_def]
  split_ifs with h
  · exact Classical.choose_spec h
  · exact (h (exists_isModBpdnSupportMin T y hfull hγ)).elim

/-- When $A_{N_e}$ has full column rank and $\gamma \ge 0$, `restrictedModBpdnMin` is the unique
support-restricted minimizer of $L(b)$ on $N_e$. -/
theorem restrictedModBpdnMin_isUniqueModBpdnSupportMin [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} (T : Finset J) {Ne : Finset J} {γ : ℝ} (y : I → 𝕜)
    (hfull : HasFullColRank A Ne) (hγ : 0 ≤ γ) :
    IsUniqueModBpdnSupportMin A T Ne γ y (restrictedModBpdnMin A T Ne γ y) :=
  (isUniqueModBpdnSupportMin_iff_isModBpdnSupportMin hfull hγ).mpr
    (restrictedModBpdnMin_isModBpdnSupportMin T y hfull hγ)

/-- The support-restricted minimizer `restrictedModBpdnMin` vanishes outside $N_e$. -/
lemma restrictedModBpdnMin_eq_zero_of_notMem [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Ne : Finset J) (γ : ℝ) (y : I → 𝕜) :
    ∀ j ∉ Ne, restrictedModBpdnMin A T Ne γ y j = 0 := by
  classical
  intro j hj; rw [restrictedModBpdnMin_def]
  split_ifs with h
  · exact (Classical.choose_spec h).1 j hj
  · rfl

/-- Any support-restricted minimizer of $L(b)$ on $N_e$ coincides with `restrictedModBpdnMin` under
`HasFullColRank A Ne` and $\gamma \ge 0$. -/
theorem eq_restrictedModBpdnMin_of_isModBpdnSupportMin [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Ne : Finset J} {γ : ℝ} {y : I → 𝕜} {bTilde : J → 𝕜}
    (hfull : HasFullColRank A Ne) (hγ : 0 ≤ γ)
    (hb : IsModBpdnSupportMin A T Ne γ y bTilde) :
    bTilde = restrictedModBpdnMin A T Ne γ y :=
  isModBpdnSupportMin_unique hfull hγ hb (restrictedModBpdnMin_isModBpdnSupportMin T y hfull hγ)

end ObjectiveAndMinimizers

/-! ### 2. Genie-Aided Least-Squares Estimate Supported on $N_e$ -/

section GenieLeastSquares

variable {𝕜 I J : Type*} [RCLike 𝕜]

/-- Support-restricted genie-aided least-squares subvector
$c_{N_e} := (A_{N_e}^H A_{N_e})^{-1} A_{N_e}^H y \in \mathbb{K}^{N_e}$. -/
noncomputable def genieLSOn [Fintype I] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (y : I → 𝕜) : Ne → 𝕜 :=
  (gramSubmatrix A Ne)⁻¹ *ᵥ ((colSubmatrix A Ne)ᴴ *ᵥ y)

/-- Definitional unfolding of `genieLSOn`. -/
lemma genieLSOn_def [Fintype I] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (y : I → 𝕜) :
    genieLSOn A Ne y = (gramSubmatrix A Ne)⁻¹ *ᵥ ((colSubmatrix A Ne)ᴴ *ᵥ y) := by
  unfold genieLSOn; rfl

/-- Genie-aided least-squares estimate $c := [c_{N_e}^H \ \mathbf{0}_{N_e^c}^H]^H \in \mathbb{K}^J$
supported on $N_e$. -/
noncomputable def genieLS [Fintype I] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (y : I → 𝕜) : J → 𝕜 :=
  vecExtend Ne (genieLSOn A Ne y)

/-- Definitional unfolding of `genieLS`. -/
lemma genieLS_def [Fintype I] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (y : I → 𝕜) :
    genieLS A Ne y = vecExtend Ne (genieLSOn A Ne y) := by unfold genieLS; rfl

@[simp, grind =] lemma genieLS_apply_of_mem [Fintype I] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (y : I → 𝕜) {j : J} (hj : j ∈ Ne) :
    genieLS A Ne y j = genieLSOn A Ne y ⟨j, hj⟩ := by rw [genieLS_def, vecExtend_apply_of_mem _ hj]

@[simp, grind =] lemma genieLS_apply_of_notMem [Fintype I] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (y : I → 𝕜) {j : J} (hj : j ∉ Ne) :
    genieLS A Ne y j = 0 := by rw [genieLS_def, vecExtend_apply_of_notMem _ hj]

/-- The genie-aided least-squares estimate $c$ vanishes outside $N_e$. -/
lemma genieLS_eq_zero_of_notMem [Fintype I] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (y : I → 𝕜) : ∀ j ∉ Ne, genieLS A Ne y j = 0 := by
  rw [genieLS_def]; exact vecExtend_eq_zero_of_notMem Ne (genieLSOn A Ne y)

/-- Restricting `genieLS` to $N_e$ recovers `genieLSOn`. -/
@[simp, grind =] lemma vecSub_genieLS [Fintype I] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (y : I → 𝕜) :
    vecSub Ne (genieLS A Ne y) = genieLSOn A Ne y := by rw [genieLS_def, vecSub_vecExtend]

/-- Multiplying $A$ by $c = \mathrm{genieLS}(A, N_e, y)$ equals $A_{N_e} c_{N_e}$. -/
theorem mulVec_genieLS [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (y : I → 𝕜) :
    A *ᵥ genieLS A Ne y = colSubmatrix A Ne *ᵥ genieLSOn A Ne y := by
  rw [genieLS_def, mulVec_vecExtend]

/-- Normal equations for the genie-aided least-squares estimate: under `HasFullColRank A Ne`,
$(A_{N_e}^H A_{N_e}) c_{N_e} = A_{N_e}^H y$. -/
theorem gramSubmatrix_mulVec_genieLSOn [Fintype I] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} (hfull : HasFullColRank A Ne) (y : I → 𝕜) :
    gramSubmatrix A Ne *ᵥ genieLSOn A Ne y = (colSubmatrix A Ne)ᴴ *ᵥ y := by
  rw [genieLSOn_def, Matrix.mulVec_mulVec, gramSubmatrix_mul_inv hfull, Matrix.one_mulVec]

/-- Normal-equation orthogonality on $N_e$: under `HasFullColRank A Ne`,
$A_{N_e}^H(y - A_{N_e} c_{N_e}) = 0$. -/
theorem colSubmatrix_conjTranspose_mulVec_sub_genieLS [Fintype I] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} (hfull : HasFullColRank A Ne) (y : I → 𝕜) :
    (colSubmatrix A Ne)ᴴ *ᵥ (y - colSubmatrix A Ne *ᵥ genieLSOn A Ne y) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← gramSubmatrix_def,
    gramSubmatrix_mulVec_genieLSOn hfull y, sub_self]

/-- For every column index $\omega \in N_e$, the genie-aided least-squares residual
$y - A_{N_e} c_{N_e}$ is orthogonal to $A_\omega$:
$(A^H(y - A_{N_e} c_{N_e}))_\omega = 0$. -/
theorem conjTranspose_mulVec_sub_genieLS_apply_of_mem [Fintype I] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} (hfull : HasFullColRank A Ne) (y : I → 𝕜)
    {ω : J} (hω : ω ∈ Ne) :
    (Aᴴ *ᵥ (y - colSubmatrix A Ne *ᵥ genieLSOn A Ne y)) ω = 0 := by
  have hrow : (Aᴴ *ᵥ (y - colSubmatrix A Ne *ᵥ genieLSOn A Ne y)) ω =
      ((colSubmatrix A Ne)ᴴ *ᵥ (y - colSubmatrix A Ne *ᵥ genieLSOn A Ne y)) ⟨ω, hω⟩ := rfl
  rw [hrow, colSubmatrix_conjTranspose_mulVec_sub_genieLS hfull y, Pi.zero_apply]

/-- Orthogonality between the genie-aided least-squares residual $y - A c$ and any column-space
difference $A c - A b$ for $b$ supported on $N_e$: $(y - A c)^H (A c - A b) = 0$. -/
theorem dotProduct_star_sub_genieLS_mulVec_eq_zero [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} (hfull : HasFullColRank A Ne) (y : I → 𝕜)
    {b : J → 𝕜} (hb : ∀ j ∉ Ne, b j = 0) :
    dotProduct (star (y - A *ᵥ genieLS A Ne y)) (A *ᵥ genieLS A Ne y - A *ᵥ b) = 0 := by
  rw [mulVec_genieLS, mulVec_eq_colSubmatrix_mulVec A hb, ← Matrix.mulVec_sub,
    dotProduct_star_mulVec, colSubmatrix_conjTranspose_mulVec_sub_genieLS hfull y,
    star_zero, zero_dotProduct]

/-- Reduced support-restricted objective function
$F(b) = \frac{1}{2}\|A_{N_e} c_{N_e} - A_{N_e} b_{N_e}\|_2^2 + \gamma \|b_{T^c}\|_1$ obtained by
eliminating the orthogonal least-squares residual $y - A_{N_e} c_{N_e}$. -/
noncomputable def reducedSupportObj [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Ne : Finset J) (γ : ℝ) (y : I → 𝕜) (b : J → 𝕜) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ genieLSOn A Ne y -
      colSubmatrix A Ne *ᵥ vecSub Ne b)‖ ^ 2 + γ * vecL1NormCompl T b

/-- Definitional unfolding of `reducedSupportObj`. -/
lemma reducedSupportObj_def [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Ne : Finset J) (γ : ℝ) (y : I → 𝕜) (b : J → 𝕜) :
    reducedSupportObj A T Ne γ y b =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ genieLSOn A Ne y -
          colSubmatrix A Ne *ᵥ vecSub Ne b)‖ ^ 2 + γ * vecL1NormCompl T b := by
  unfold reducedSupportObj; rfl

/-- Pythagorean decomposition of the Modified-BPDN objective on $N_e$: for every $b$ supported on
$N_e$, $L(b) = F(b) + \frac{1}{2}\|y - A_{N_e} c_{N_e}\|_2^2$. -/
theorem modBpdnObj_eq_reducedSupportObj_add [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} (T : Finset J) {Ne : Finset J} (hfull : HasFullColRank A Ne)
    (γ : ℝ) (y : I → 𝕜) {b : J → 𝕜} (hb : ∀ j ∉ Ne, b j = 0) :
    modBpdnObj A T γ y b =
      reducedSupportObj A T Ne γ y b +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - colSubmatrix A Ne *ᵥ genieLSOn A Ne y)‖ ^ 2 := by
  have hsplit : y - A *ᵥ b =
      (y - A *ᵥ genieLS A Ne y) + (A *ᵥ genieLS A Ne y - A *ᵥ b) := by abel
  have horth := dotProduct_star_sub_genieLS_mulVec_eq_zero hfull y hb
  rw [modBpdnObj_def, reducedSupportObj_def, hsplit, norm_toLp2_add_sq, horth, map_zero,
    mulVec_genieLS, mulVec_eq_colSubmatrix_mulVec A hb]
  ring

/-- On vectors supported on $N_e$, minimizing $L(b)$ is equivalent to minimizing the reduced
objective $F(b)$. -/
theorem isModBpdnSupportMin_iff_reducedSupportObj_le [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Ne : Finset J} (hfull : HasFullColRank A Ne)
    {γ : ℝ} {y : I → 𝕜} {bTilde : J → 𝕜} :
    IsModBpdnSupportMin A T Ne γ y bTilde ↔
      (∀ j ∉ Ne, bTilde j = 0) ∧
        ∀ b : J → 𝕜, (∀ j ∉ Ne, b j = 0) →
          reducedSupportObj A T Ne γ y bTilde ≤ reducedSupportObj A T Ne γ y b := by
  refine ⟨fun ⟨hsupp, hmin⟩ ↦ ⟨hsupp, fun b hb ↦ ?_⟩,
    fun ⟨hsupp, hmin⟩ ↦ ⟨hsupp, fun b hb ↦ ?_⟩⟩
  · have h := hmin b hb
    rw [modBpdnObj_eq_reducedSupportObj_add T hfull γ y hsupp,
      modBpdnObj_eq_reducedSupportObj_add T hfull γ y hb] at h; linarith
  · have h := hmin b hb
    rw [modBpdnObj_eq_reducedSupportObj_add T hfull γ y hsupp,
      modBpdnObj_eq_reducedSupportObj_add T hfull γ y hb]; linarith

/-- Exact error representation of the support-restricted genie-aided least-squares subvector
$c_{N_e} - x_{N_e} = (A_{N_e}^H A_{N_e})^{-1} A_{N_e}^H w$ under $y = A x + w$ when $x$ is
supported on $N_e$ and $A_{N_e}$ has full column rank. -/
theorem genieLSOn_noisyMeasurement_sub_vecSub [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} (hfull : HasFullColRank A Ne)
    {x : J → 𝕜} (hx : ∀ j ∉ Ne, x j = 0) (w : I → 𝕜) :
    genieLSOn A Ne (noisyMeasurement A x w) - vecSub Ne x =
      ((gramSubmatrix A Ne)⁻¹ * (colSubmatrix A Ne)ᴴ) *ᵥ w := by
  rw [genieLSOn_def, noisyMeasurement_def, mulVec_eq_colSubmatrix_mulVec A hx,
    Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_mulVec (vecSub Ne x) (colSubmatrix A Ne)ᴴ (colSubmatrix A Ne),
    ← gramSubmatrix_def,
    Matrix.mulVec_mulVec (vecSub Ne x) (gramSubmatrix A Ne)⁻¹ (gramSubmatrix A Ne),
    inv_mul_gramSubmatrix hfull, Matrix.one_mulVec, add_sub_cancel_left, Matrix.mulVec_mulVec]

/-- Exact full-vector error representation of the genie-aided least-squares estimate:
$c - x = [((A_{N_e}^H A_{N_e})^{-1} A_{N_e}^H w)^H \ \mathbf{0}_{N_e^c}^H]^H$ when $x$ is supported
on $N_e$ and $A_{N_e}$ has full column rank. -/
theorem genieLS_noisyMeasurement_sub [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} (hfull : HasFullColRank A Ne)
    {x : J → 𝕜} (hx : ∀ j ∉ Ne, x j = 0) (w : I → 𝕜) :
    genieLS A Ne (noisyMeasurement A x w) - x =
      vecExtend Ne (((gramSubmatrix A Ne)⁻¹ * (colSubmatrix A Ne)ᴴ) *ᵥ w) := by
  rw [← genieLSOn_noisyMeasurement_sub_vecSub hfull hx w, vecExtend_sub,
    vecExtend_vecSub_eq_self hx, genieLS_def]

/-- Operator-norm $\ell_\infty$ bound on the genie-aided least-squares error:
$\|c - x\|_\infty \le \|(A_{N_e}^H A_{N_e})^{-1} A_{N_e}^H\|_\infty \|w\|_\infty$. -/
theorem norm_genieLS_sub_le [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} (hfull : HasFullColRank A Ne)
    {x : J → 𝕜} (hx : ∀ j ∉ Ne, x j = 0) (w : I → 𝕜) :
    ‖genieLS A Ne (noisyMeasurement A x w) - x‖ ≤
      ‖(gramSubmatrix A Ne)⁻¹ * (colSubmatrix A Ne)ᴴ‖ * ‖w‖ := by
  rw [genieLS_noisyMeasurement_sub hfull hx w, norm_vecExtend_eq]
  exact Matrix.linfty_opNorm_mulVec _ w

/-- Operator-norm $\ell_2$ bound on the genie-aided least-squares error:
$\|c - x\|_2 \le \|(A_{N_e}^H A_{N_e})^{-1} A_{N_e}^H\|_2 \|w\|_2$. -/
theorem norm_toLp2_genieLS_sub_le [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} (hfull : HasFullColRank A Ne)
    {x : J → 𝕜} (hx : ∀ j ∉ Ne, x j = 0) (w : I → 𝕜) :
    ‖WithLp.toLp 2 (genieLS A Ne (noisyMeasurement A x w) - x)‖ ≤
      Matrix.l2OpNorm ((gramSubmatrix A Ne)⁻¹ * (colSubmatrix A Ne)ᴴ) * ‖WithLp.toLp 2 w‖ := by
  rw [genieLS_noisyMeasurement_sub hfull hx w, norm_toLp2_vecExtend]
  exact norm_toLp2_mulVec_le_l2OpNorm _ w

/-- Restricted-isometry $\ell_2$ bound on the genie-aided least-squares error:
$\|c - x\|_2 \le \|w\|_2 / \sqrt{1 - \delta_{|N_e|}}$ when $A$ satisfies the RIP of order $|N_e|$
with $\delta_{|N_e|} < 1$ and $x$ is supported on $N_e$. -/
theorem norm_toLp2_genieLS_sub_le_of_rip [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} {δNe : ℝ}
    (hrip : Matrix.IsRCLikeRestrictedIsometry A Ne.card δNe) (hδ : δNe < 1)
    {x : J → 𝕜} (hx : ∀ j ∉ Ne, x j = 0) (w : I → 𝕜) :
    ‖WithLp.toLp 2 (genieLS A Ne (noisyMeasurement A x w) - x)‖ ≤
      ‖WithLp.toLp 2 w‖ / Real.sqrt (1 - δNe) := by
  classical
  have hfull : HasFullColRank A Ne := hasFullColRank_of_rip hrip hδ
  calc ‖WithLp.toLp 2 (genieLS A Ne (noisyMeasurement A x w) - x)‖
    _ ≤ Matrix.l2OpNorm ((gramSubmatrix A Ne)⁻¹ * (colSubmatrix A Ne)ᴴ) * ‖WithLp.toLp 2 w‖ :=
        norm_toLp2_genieLS_sub_le hfull hx w
    _ ≤ (1 / Real.sqrt (1 - δNe)) * ‖WithLp.toLp 2 w‖ :=
        mul_le_mul_of_nonneg_right
          (l2OpNorm_gramSubmatrix_inv_mul_conjTranspose_le hrip hδ) (norm_nonneg _)
    _ = ‖WithLp.toLp 2 w‖ / Real.sqrt (1 - δNe) := one_div_mul_eq_div _ _

end GenieLeastSquares

/-! ### 3. Subgradient of $\|b_{T^c}\|_1$ and Support-Restricted Optimality & Error Bounds -/

section SubgradientAndLemma1

variable {𝕜 I J : Type*} [RCLike 𝕜]

/-- Subdifferential $\partial(\|b_{T^c}\|_1)$ of the complement $\ell_1$ seminorm at
$b \in \mathbb{K}^J$ with respect to the real inner product $\mathrm{Re}\langle g, d \rangle$:
vectors $g \in \mathbb{K}^J$ vanishing on $T$ and satisfying $\|g_j\| \le 1$ and
$\mathrm{Re}(\overline{g_j} b_j) = \|b_j\|$ for all $j \notin T$. -/
def subgradL1Compl (T : Finset J) (b : J → 𝕜) : Set (J → 𝕜) :=
  {g : J → 𝕜 | (∀ j ∈ T, g j = 0) ∧ ∀ j ∉ T, ‖g j‖ ≤ 1 ∧ RCLike.re (star (g j) * b j) = ‖b j‖}

/-- Definitional unfolding of `subgradL1Compl`. -/
lemma subgradL1Compl_def (T : Finset J) (b : J → 𝕜) :
    subgradL1Compl T b =
      {g : J → 𝕜 | (∀ j ∈ T, g j = 0) ∧
        ∀ j ∉ T, ‖g j‖ ≤ 1 ∧ RCLike.re (star (g j) * b j) = ‖b j‖} := by
  unfold subgradL1Compl; rfl

@[simp, grind =]
lemma mem_subgradL1Compl_iff {T : Finset J} {b g : J → 𝕜} :
    g ∈ subgradL1Compl T b ↔
      (∀ j ∈ T, g j = 0) ∧ ∀ j ∉ T, ‖g j‖ ≤ 1 ∧ RCLike.re (star (g j) * b j) = ‖b j‖ := Iff.rfl

/-- Every subgradient $g \in \partial(\|b_{T^c}\|_1)$ has zero $T$-subvector: $g_T = 0$. -/
theorem vecSub_eq_zero_of_mem_subgradL1Compl {T : Finset J} {b g : J → 𝕜}
    (hg : g ∈ subgradL1Compl T b) : vecSub T g = 0 := by
  ext ⟨j, hj⟩; simp [hg.1 j hj]

/-- When $T$ and $\Delta$ are disjoint, every subgradient $g \in \partial(\|b_{T^c}\|_1)$ satisfies
$\|g_\Delta\|_\infty \le 1$. -/
theorem norm_vecSub_le_one_of_mem_subgradL1Compl {T Δ : Finset J} {b g : J → 𝕜}
    (hdisj : Disjoint T Δ) (hg : g ∈ subgradL1Compl T b) :
    ‖vecSub Δ g‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ⟨j, hjΔ⟩ ↦ ?_
  rw [vecSub_apply]; exact (hg.2 j (Finset.disjoint_right.mp hdisj hjΔ)).1

/-- Sharp repair for the subgradient norm claim: when $T$ and $\Delta$ are disjoint and
$b_\Delta \ne 0$, every subgradient $g \in \partial(\|b_{T^c}\|_1)$ satisfies
$\|g_\Delta\|_\infty = 1$. -/
theorem norm_vecSub_eq_one_of_mem_subgradL1Compl {T Δ : Finset J} {b g : J → 𝕜}
    (hdisj : Disjoint T Δ) (hg : g ∈ subgradL1Compl T b) (hbΔ : vecSub Δ b ≠ 0) :
    ‖vecSub Δ g‖ = 1 := by
  refine le_antisymm (norm_vecSub_le_one_of_mem_subgradL1Compl hdisj hg) ?_
  have hex : ∃ j : Δ, b j.1 ≠ 0 := by
    by_contra! h0
    exact hbΔ (funext fun j ↦ by rw [vecSub_apply]; exact h0 j)
  obtain ⟨⟨j, hjΔ⟩, hbj⟩ := hex
  obtain ⟨hgnorm_le, hre_eq⟩ := hg.2 j (Finset.disjoint_right.mp hdisj hjΔ)
  have hle_mul : 1 * ‖b j‖ ≤ ‖g j‖ * ‖b j‖ := by
    calc 1 * ‖b j‖ = RCLike.re (star (g j) * b j) := by rw [one_mul, hre_eq]
      _ ≤ ‖star (g j) * b j‖ := RCLike.re_le_norm _
      _ = ‖g j‖ * ‖b j‖ := by rw [norm_mul, norm_star]
  have hgnorm_eq : ‖g j‖ = 1 :=
    le_antisymm hgnorm_le (le_of_mul_le_mul_right hle_mul (norm_pos_iff.mpr hbj))
  simpa only [vecSub_apply, hgnorm_eq] using norm_le_pi_norm (vecSub Δ g) ⟨j, hjΔ⟩

/-- When $T$ and $\Delta$ are disjoint, every subgradient $g \in \partial(\|b_{T^c}\|_1)$ satisfies
$\|g_\Delta\|_2 \le \sqrt{|\Delta|}$. -/
theorem norm_toLp2_vecSub_le_sqrt_card_of_mem_subgradL1Compl {T Δ : Finset J} {b g : J → 𝕜}
    (hdisj : Disjoint T Δ) (hg : g ∈ subgradL1Compl T b) :
    ‖WithLp.toLp 2 (vecSub Δ g)‖ ≤ Real.sqrt Δ.card := by
  calc ‖WithLp.toLp 2 (vecSub Δ g)‖
    _ ≤ Real.sqrt (Fintype.card Δ) * ‖vecSub Δ g‖ :=
        norm_toLp2_le_sqrt_card_mul_norm (vecSub Δ g)
    _ = Real.sqrt Δ.card * ‖vecSub Δ g‖ := by rw [Fintype.card_coe]
    _ ≤ Real.sqrt Δ.card * 1 :=
        mul_le_mul_of_nonneg_left
          (norm_vecSub_le_one_of_mem_subgradL1Compl hdisj hg) (Real.sqrt_nonneg _)
    _ = Real.sqrt Δ.card := mul_one _

/-- Fundamental subgradient inequality for $\partial(\|b_{T^c}\|_1)$: for any
$g \in \partial(\|\tilde{b}_{T^c}\|_1)$ and $b \in \mathbb{K}^J$,
$\mathrm{Re}(g^H (b - \tilde{b})) \le \|b_{T^c}\|_1 - \|\tilde{b}_{T^c}\|_1$. -/
theorem re_dotProduct_star_sub_le_vecL1NormCompl_sub_of_mem_subgradL1Compl
    [Fintype J] [DecidableEq J] {T : Finset J} {bTilde g : J → 𝕜}
    (hg : g ∈ subgradL1Compl T bTilde) (b : J → 𝕜) :
    RCLike.re (dotProduct (star g) (b - bTilde)) ≤
      vecL1NormCompl T b - vecL1NormCompl T bTilde := by
  simp only [dotProduct, Pi.star_apply]
  rw [← Finset.sum_add_sum_compl T (fun j ↦ star (g j) * (b - bTilde) j)]
  have hT0 : ∑ j ∈ T, star (g j) * (b - bTilde) j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hg.1 j hj, star_zero, zero_mul]
  rw [hT0, zero_add, map_sum, vecL1NormCompl_eq_sum, vecL1NormCompl_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  obtain ⟨hnorm_le, hre_eq⟩ := hg.2 j (Finset.mem_compl.mp hj)
  have hgb : RCLike.re (star (g j) * b j) ≤ ‖b j‖ := by
    calc RCLike.re (star (g j) * b j)
      _ ≤ ‖star (g j) * b j‖ := RCLike.re_le_norm _
      _ = ‖g j‖ * ‖b j‖ := by rw [norm_mul, norm_star]
      _ ≤ 1 * ‖b j‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg (b j))
      _ = ‖b j‖ := one_mul _
  simp only [Pi.sub_apply, mul_sub, map_sub]; linarith

private lemma re_star_mul_self (z : 𝕜) : RCLike.re (star z * z) = ‖z‖ ^ 2 := by
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma eq_zero_of_forall_quad_nonneg {r : 𝕜} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ d : 𝕜, 0 ≤ -RCLike.re (star r * d) + a * ‖d‖ ^ 2) : r = 0 := by
  set t : ℝ := 1 / (2 * a + 1)
  have hpos : 0 < 2 * a + 1 := by linarith
  have ht_pos : 0 < t := one_div_pos.mpr hpos
  have hd := h ((t : 𝕜) * r)
  have hre : RCLike.re (star r * ((t : 𝕜) * r)) = t * ‖r‖ ^ 2 := by
    rw [← mul_assoc, mul_comm (star r) (t : 𝕜), mul_assoc, RCLike.re_ofReal_mul, re_star_mul_self]
  have hnorm : ‖(t : 𝕜) * r‖ = t * ‖r‖ := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos ht_pos]
  rw [hre, hnorm, mul_pow] at hd
  have hrew : -(t * ‖r‖ ^ 2) + a * (t ^ 2 * ‖r‖ ^ 2) = -(‖r‖ ^ 2 * (a + 1)) / (2 * a + 1) ^ 2 := by
    dsimp only [t]; field_simp [hpos.ne']; ring
  rw [hrew, le_div_iff₀ (sq_pos_of_pos hpos), zero_mul] at hd
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg ‖r‖)))

private lemma one_dim_subgrad_of_quad_norm_ineq {r x : 𝕜} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 ≤ γ)
    (h : ∀ d : 𝕜, 0 ≤ -RCLike.re (star r * d) + a * ‖d‖ ^ 2 + γ * (‖x + d‖ - ‖x‖)) :
    ‖r‖ ≤ γ ∧ RCLike.re (star r * x) = γ * ‖x‖ := by
  have hr_le : ‖r‖ ≤ γ := by
    by_cases hr0 : r = 0
    · simpa [hr0] using hγ
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hden_pos : 0 < a * ‖r‖ + 1 := by positivity
      set t : ℝ := ε / (a * ‖r‖ + 1)
      have ht_pos : 0 < t := div_pos hε hden_pos
      have hd := h ((t : 𝕜) * r)
      have hre : RCLike.re (star r * ((t : 𝕜) * r)) = t * ‖r‖ ^ 2 := by
        rw [← mul_assoc, mul_comm (star r) (t : 𝕜), mul_assoc,
          RCLike.re_ofReal_mul, re_star_mul_self]
      have hnorm : ‖(t : 𝕜) * r‖ = t * ‖r‖ := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos ht_pos]
      have htri : ‖x + (t : 𝕜) * r‖ - ‖x‖ ≤ t * ‖r‖ := by linarith [norm_add_le x ((t : 𝕜) * r)]
      rw [hre, hnorm] at hd
      have hdiv : ‖r‖ ≤ γ + a * t * ‖r‖ :=
        le_of_mul_le_mul_left (by nlinarith) (mul_pos ht_pos (norm_pos_iff.mpr hr0))
      have hat : a * t * ‖r‖ ≤ ε := by
        rw [show a * t * ‖r‖ = (a * ‖r‖) * ε / (a * ‖r‖ + 1) by dsimp only [t]; ring,
          div_le_iff₀ hden_pos]; nlinarith
      linarith
  refine ⟨hr_le, le_antisymm ?_ ?_⟩
  · exact (RCLike.re_le_norm _).trans (by
      rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_right hr_le (norm_nonneg x))
  · by_cases hx0 : x = 0
    · simp [hx0]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hden_pos : 0 < a * ‖x‖ ^ 2 + 1 := by positivity
      set s : ℝ := min (1 / 2 : ℝ) (ε / (a * ‖x‖ ^ 2 + 1))
      have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hε hden_pos)
      have hs_lt_one : 0 < 1 - s := by linarith [min_le_left (1 / 2 : ℝ) (ε / (a * ‖x‖ ^ 2 + 1))]
      have hd := h (-((s : 𝕜) * x))
      have hre : RCLike.re (star r * (-((s : 𝕜) * x))) = -(s * RCLike.re (star r * x)) := by
        rw [mul_neg, map_neg, ← mul_assoc, mul_comm (star r) (s : 𝕜), mul_assoc,
          RCLike.re_ofReal_mul]
      have hnorm : ‖-((s : 𝕜) * x)‖ = s * ‖x‖ := by
        rw [norm_neg, norm_mul, RCLike.norm_ofReal, abs_of_pos hs_pos]
      have hnorm_diff : ‖x + -((s : 𝕜) * x)‖ - ‖x‖ = -(s * ‖x‖) := by
        rw [show x + -((s : 𝕜) * x) = ((1 - s : ℝ) : 𝕜) * x by push_cast; ring,
          norm_mul, RCLike.norm_ofReal, abs_of_pos hs_lt_one]; ring
      rw [hre, hnorm, hnorm_diff] at hd
      have hdiv : γ * ‖x‖ ≤ RCLike.re (star r * x) + a * s * ‖x‖ ^ 2 :=
        le_of_mul_le_mul_left (by nlinarith) hs_pos
      have has : a * s * ‖x‖ ^ 2 ≤ ε := calc a * s * ‖x‖ ^ 2
        _ ≤ a * (ε / (a * ‖x‖ ^ 2 + 1)) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
              (sq_nonneg _)
        _ = (a * ‖x‖ ^ 2) * ε / (a * ‖x‖ ^ 2 + 1) := by ring
        _ ≤ ε := by rw [div_le_iff₀ hden_pos]; nlinarith
      linarith

private lemma vecL1NormCompl_add_single_sub [Fintype J] [DecidableEq J]
    (T : Finset J) (b : J → 𝕜) (j : J) (d : 𝕜) :
    vecL1NormCompl T (b + d • Pi.single j (1 : 𝕜)) - vecL1NormCompl T b =
      if j ∈ T then 0 else ‖b j + d‖ - ‖b j‖ := by
  rw [vecL1NormCompl_eq_sum, vecL1NormCompl_eq_sum, ← Finset.sum_sub_distrib]
  split_ifs with hjT
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [Pi.single_eq_of_ne (fun h : k = j ↦ (Finset.mem_compl.mp hk) (h ▸ hjT))]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkne; simp [Pi.single_eq_of_ne hkne]
    · intro hjTc; exact (hjTc (Finset.mem_compl.mpr hjT)).elim

/-- Necessary and sufficient subgradient-Gram optimality characterization of the support-restricted
minimizer $\tilde{b}$ on $N_e = T \cup \Delta$: under `HasFullColRank A (T ∪ Δ)`, $\gamma \ge 0$,
and $\mathrm{supp}(\tilde{b}) \subseteq T \cup \Delta$, $\tilde{b}$ minimizes $L(b)$ over vectors
supported on $T \cup \Delta$ if and only if
$c_{T \cup \Delta} - \tilde{b}_{T \cup \Delta} = \gamma (A_{T \cup \Delta}^H A_{T \cup \Delta})^{-1}
g_{T \cup \Delta}$ for some $g \in \partial(\|\tilde{b}_{T^c}\|_1)$. -/
theorem isModBpdnSupportMin_iff_exists_subgrad_gram_eq [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J}
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ) (y : I → 𝕜)
    {bTilde : J → 𝕜} (hbTilde : ∀ j ∉ T ∪ Δ, bTilde j = 0) :
    IsModBpdnSupportMin A T (T ∪ Δ) γ y bTilde ↔
      ∃ g ∈ subgradL1Compl T bTilde,
        genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde =
          (γ : 𝕜) • ((gramSubmatrix A (T ∪ Δ))⁻¹ *ᵥ vecSub (T ∪ Δ) g) := by
  set Ne : Finset J := T ∪ Δ
  set cNe : Ne → 𝕜 := genieLSOn A Ne y
  set uTilde : Ne → 𝕜 := vecSub Ne bTilde
  set r : Ne → 𝕜 := gramSubmatrix A Ne *ᵥ (cNe - uTilde)
  have hquad_expand : ∀ u : Ne → 𝕜,
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ cNe - colSubmatrix A Ne *ᵥ u)‖ ^ 2 -
        (1 / 2 : ℝ) *
          ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ cNe - colSubmatrix A Ne *ᵥ uTilde)‖ ^ 2 =
      -RCLike.re (dotProduct (star r) (u - uTilde)) +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ (u - uTilde))‖ ^ 2 := by
    intro u
    have hdiff : colSubmatrix A Ne *ᵥ cNe - colSubmatrix A Ne *ᵥ u =
        (colSubmatrix A Ne *ᵥ cNe - colSubmatrix A Ne *ᵥ uTilde) -
          colSubmatrix A Ne *ᵥ (u - uTilde) := by rw [Matrix.mulVec_sub]; abel
    have hdot : dotProduct (star (colSubmatrix A Ne *ᵥ cNe - colSubmatrix A Ne *ᵥ uTilde))
        (colSubmatrix A Ne *ᵥ (u - uTilde)) = dotProduct (star r) (u - uTilde) := by
      dsimp only [r]
      rw [← Matrix.mulVec_sub, dotProduct_star_mulVec, Matrix.mulVec_mulVec, ← gramSubmatrix_def]
    rw [hdiff, norm_toLp2_sub_sq, hdot]; ring
  rw [isModBpdnSupportMin_iff_reducedSupportObj_le hfull]
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun ⟨g, hg, hgram⟩ ↦ ⟨hbTilde, fun b hb ↦ ?_⟩⟩
  · let aCoeff (j : J) : ℝ :=
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ vecSub Ne (Pi.single j (1 : 𝕜)))‖ ^ 2
    have hcoord : ∀ (j : J) (hj : j ∈ Ne) (d : 𝕜),
        0 ≤ -RCLike.re (star (r ⟨j, hj⟩) * d) + aCoeff j * ‖d‖ ^ 2 +
          γ * (if j ∈ T then 0 else ‖bTilde j + d‖ - ‖bTilde j‖) := by
      intro j hj d
      set e : Ne → 𝕜 := vecSub Ne (Pi.single j (1 : 𝕜))
      set b : J → 𝕜 := bTilde + d • Pi.single j (1 : 𝕜)
      have hb_supp : ∀ k ∉ Ne, b k = 0 := fun k hk ↦ by
        simp [b, hbTilde k hk, Pi.single_eq_of_ne (fun h : k = j ↦ hk (h ▸ hj))]
      have hineq := sub_nonneg.mpr (hmin b hb_supp)
      have hdiff_u : vecSub Ne b - uTilde = d • e := by
        dsimp only [b, uTilde, e]; rw [vecSub_add, vecSub_smul, add_sub_cancel_left]
      have hdot_single : dotProduct (star r) e = star (r ⟨j, hj⟩) := by
        have hsingle : e = Pi.single ⟨j, hj⟩ (1 : 𝕜) := by
          ext ⟨k, hk⟩
          by_cases hkj : k = j
          · subst hkj; simp [e]
          · simp [e, Pi.single_eq_of_ne hkj,
              Pi.single_eq_of_ne (fun h : (⟨k, hk⟩ : Ne) = ⟨j, hj⟩ ↦ hkj (congrArg Subtype.val h))]
        rw [hsingle, dotProduct_single, mul_one, Pi.star_apply]
      have hq := hquad_expand (vecSub Ne b)
      have hsmul_dot : dotProduct (star r) (d • e) = star (r ⟨j, hj⟩) * d := by
        rw [dotProduct_smul, hdot_single, smul_eq_mul, mul_comm]
      have hsmul_norm : ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ (d • e))‖ ^ 2 =
          ‖d‖ ^ 2 * ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ e)‖ ^ 2 := by
        rw [Matrix.mulVec_smul]
        change ‖d • WithLp.toLp 2 (colSubmatrix A Ne *ᵥ e)‖ ^ 2 = _; rw [norm_smul, mul_pow]
      rw [hdiff_u, hsmul_dot, hsmul_norm] at hq
      have hobj_diff :
          reducedSupportObj A T Ne γ y b - reducedSupportObj A T Ne γ y bTilde =
            ((1 / 2 : ℝ) *
                ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ cNe - colSubmatrix A Ne *ᵥ vecSub Ne b)‖ ^ 2 -
              (1 / 2 : ℝ) *
                ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ cNe - colSubmatrix A Ne *ᵥ uTilde)‖ ^ 2) +
            γ * (vecL1NormCompl T b - vecL1NormCompl T bTilde) := by
        simp only [reducedSupportObj_def, cNe, uTilde]; ring
      rw [hobj_diff, hq, show b = bTilde + d • Pi.single j 1 from rfl,
        vecL1NormCompl_add_single_sub] at hineq
      dsimp only [aCoeff, e] at hineq ⊢; linarith
    have hrT : ∀ (j : J) (hj : j ∈ Ne), j ∈ T → r ⟨j, hj⟩ = 0 := fun j hj hjT ↦
      eq_zero_of_forall_quad_nonneg (a := aCoeff j) (by positivity) fun d ↦ by
        simpa [hjT] using hcoord j hj d
    have hrΔ : ∀ (j : J) (hj : j ∈ Ne), j ∉ T →
        ‖r ⟨j, hj⟩‖ ≤ γ ∧ RCLike.re (star (r ⟨j, hj⟩) * bTilde j) = γ * ‖bTilde j‖ :=
      fun j hj hjnotT ↦ one_dim_subgrad_of_quad_norm_ineq (a := aCoeff j) (by positivity) hγ
        fun d ↦ by simpa [hjnotT] using hcoord j hj d
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · let g : J → 𝕜 := fun j ↦
        if j ∈ T then 0 else if bTilde j = 0 then 0 else ((‖bTilde j‖ : ℝ) : 𝕜)⁻¹ * bTilde j
      have hg_mem : g ∈ subgradL1Compl T bTilde := by
        refine ⟨fun j hjT ↦ by simp [g, hjT], fun j hjnotT ↦ ?_⟩
        dsimp only [g]; simp only [hjnotT, ↓reduceIte]
        split_ifs with h0
        · simp [h0]
        · have hpos : 0 < ‖bTilde j‖ := norm_pos_iff.mpr h0
          refine ⟨?_, ?_⟩
          · rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
          · rw [star_mul', star_inv₀, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.star_def,
              mul_assoc, ← RCLike.ofReal_inv, RCLike.re_ofReal_mul, re_star_mul_self, sq,
              ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      have hr0 : r = 0 := by
        ext ⟨j, hj⟩; by_cases hjT : j ∈ T
        · exact hrT j hj hjT
        · exact norm_le_zero_iff.mp (hrΔ j hj hjT).1
      have hsub0 : cNe - uTilde = 0 := by
        rw [← Matrix.one_mulVec (cNe - uTilde), ← inv_mul_gramSubmatrix hfull,
          ← Matrix.mulVec_mulVec]
        change (gramSubmatrix A Ne)⁻¹ *ᵥ r = 0; rw [hr0, Matrix.mulVec_zero]
      exact ⟨g, hg_mem, by simp [hsub0]⟩
    · let g : J → 𝕜 := fun j ↦
        if hj : j ∈ Ne then if j ∈ T then 0 else ((γ : ℝ) : 𝕜)⁻¹ * r ⟨j, hj⟩ else 0
      have hγk : ((γ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hγ_pos.ne'
      have hg_mem : g ∈ subgradL1Compl T bTilde := by
        refine ⟨fun j hjT ↦ by dsimp only [g]; split_ifs <;> rfl, fun j hjnotT ↦ ?_⟩
        dsimp only [g]
        by_cases hj : j ∈ Ne
        · simp only [hj, ↓reduceDIte, hjnotT, ↓reduceIte]
          obtain ⟨hnorm_le, hre_eq⟩ := hrΔ j hj hjnotT
          refine ⟨?_, ?_⟩
          · rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hγ_pos, inv_mul_eq_div,
              div_le_one hγ_pos]; exact hnorm_le
          · rw [star_mul', star_inv₀, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.star_def,
              mul_assoc, ← RCLike.ofReal_inv, RCLike.re_ofReal_mul, hre_eq, ← mul_assoc,
              inv_mul_cancel₀ hγ_pos.ne', one_mul]
        · simp [hj, hbTilde j hj]
      have hrg : r = (γ : 𝕜) • vecSub Ne g := by
        ext ⟨j, hj⟩
        simp only [Pi.smul_apply, vecSub_apply, smul_eq_mul, g, hj, ↓reduceDIte]
        by_cases hjT : j ∈ T
        · simp only [hjT, ↓reduceIte, mul_zero, hrT j hj hjT]
        · simp only [hjT, ↓reduceIte, mul_inv_cancel_left₀ hγk]
      refine ⟨g, hg_mem, ?_⟩
      rw [← Matrix.mulVec_smul, ← hrg]
      dsimp only [r]; rw [Matrix.mulVec_mulVec, inv_mul_gramSubmatrix hfull, Matrix.one_mulVec]
  · have hr_eq : r = (γ : 𝕜) • vecSub Ne g := by
      dsimp only [r, cNe, uTilde]
      rw [hgram, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        gramSubmatrix_mul_inv hfull, Matrix.one_mulVec]
    have hdot_eq : dotProduct (star (vecSub Ne g)) (vecSub Ne b - uTilde) =
        dotProduct (star g) (b - bTilde) := by
      rw [← vecSub_sub, dotProduct, dotProduct, Finset.univ_eq_attach]
      simp only [Pi.star_apply, vecSub_apply]
      rw [Finset.sum_attach Ne (fun j ↦ star (g j) * (b - bTilde) j)]
      exact Finset.sum_subset (Finset.subset_univ Ne) fun j _ hj ↦ by simp [hb j hj, hbTilde j hj]
    have hstar_r : star r = (γ : 𝕜) • star (vecSub Ne g) := by
      rw [hr_eq]; ext j
      simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', RCLike.star_def,
        RCLike.conj_ofReal, mul_comm]
    have hq := hquad_expand (vecSub Ne b)
    rw [hstar_r, smul_dotProduct, smul_eq_mul, RCLike.re_ofReal_mul, hdot_eq] at hq
    have hγ_dot := mul_le_mul_of_nonneg_left
      (re_dotProduct_star_sub_le_vecL1NormCompl_sub_of_mem_subgradL1Compl hg b) hγ
    have hsq_nonneg : 0 ≤ ‖WithLp.toLp 2 (colSubmatrix A Ne *ᵥ (vecSub Ne b - uTilde))‖ ^ 2 :=
      sq_nonneg _
    simp only [reducedSupportObj_def]; linarith

private lemma smul_vecSub_eq_vecPairExtend_zero [DecidableEq J]
    {T Δ : Finset J} (hdisj : Disjoint T Δ) {b g : J → 𝕜} (hg : g ∈ subgradL1Compl T b) (c : 𝕜) :
    c • vecSub (T ∪ Δ) g = vecPairExtend T Δ 0 (c • vecSub Δ g) := by
  ext ⟨j, hj⟩
  rcases Finset.mem_union.mp hj with hjT | hjΔ
  · rw [vecPairExtend_apply_of_mem_left hdisj 0 _ hjT, Pi.zero_apply,
      Pi.smul_apply, vecSub_apply, hg.1 j hjT, smul_zero]
  · rw [vecPairExtend_apply_of_mem_right hdisj 0 _ hjΔ]; simp

/-- Block-subgradient necessary and sufficient condition for $\tilde{b}$ to be the unique
support-restricted minimizer of $L(b)$ on $N_e = T \cup \Delta$:
$c_{N_e} - \tilde{b}_{N_e} =
[-\gamma (A_T^H A_T)^{-1} A_T^H A_\Delta (A_\Delta^H M A_\Delta)^{-1} g_\Delta; \
\gamma (A_\Delta^H M A_\Delta)^{-1} g_\Delta]$ for some $g \in \partial(\|\tilde{b}_{T^c}\|_1)$.
-/
theorem lemma1_unique_support_min_iff_block_subgrad [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ) (y : I → 𝕜)
    {bTilde : J → 𝕜} (hbTilde : ∀ j ∉ T ∪ Δ, bTilde j = 0) :
    IsUniqueModBpdnSupportMin A T (T ∪ Δ) γ y bTilde ↔
      ∃ g ∈ subgradL1Compl T bTilde,
        genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde =
          vecPairExtend T Δ
            (-((γ : 𝕜) • (blockInvTop A T Δ *ᵥ vecSub Δ g)))
            ((γ : 𝕜) • (blockInvBot A T Δ *ᵥ vecSub Δ g)) := by
  rw [isUniqueModBpdnSupportMin_iff_isModBpdnSupportMin hfull hγ,
    isModBpdnSupportMin_iff_exists_subgrad_gram_eq hfull hγ y hbTilde]
  refine ⟨fun ⟨g, hg, h⟩ ↦ ⟨g, hg, ?_⟩, fun ⟨g, hg, h⟩ ↦ ⟨g, hg, ?_⟩⟩
  · rw [h, ← Matrix.mulVec_smul, smul_vecSub_eq_vecPairExtend_zero hdisj hg (γ : 𝕜),
      gramSubmatrix_inv_mulVec_block hdisj hfull ((γ : 𝕜) • vecSub Δ g),
      Matrix.mulVec_smul, Matrix.mulVec_smul]
  · rw [h, ← Matrix.mulVec_smul (blockInvTop A T Δ), ← Matrix.mulVec_smul (blockInvBot A T Δ),
      ← gramSubmatrix_inv_mulVec_block hdisj hfull ((γ : 𝕜) • vecSub Δ g),
      ← smul_vecSub_eq_vecPairExtend_zero hdisj hg (γ : 𝕜), Matrix.mulVec_smul]

/-- Counterexample refuting the unqualified equality $\|g_\Delta\|_\infty = 1$ in Lemma 1 part 1
when $\tilde{b}_\Delta = 0$: there exist an underdetermined matrix $A \in \mathbb{K}^{2 \times 3}$,
nonempty disjoint $T, \Delta \subseteq \mathrm{Fin}\,3$ with `HasFullColRank A (T ∪ Δ)`,
$\gamma > 0$, $y = 0$, and unique support-restricted minimizer $\tilde{b} = 0$ such that
$0 \in \partial(\|\tilde{b}_{T^c}\|_1)$ satisfies the Lemma 1 block identity, and every
subgradient $g \in \partial(\|\tilde{b}_{T^c}\|_1)$ satisfying the Lemma 1 block identity has
$g_\Delta = 0$ and therefore $\|g_\Delta\|_\infty \ne 1$. -/
theorem lemma1_subgrad_norm_eq_one_false_of_zero_unknown :
    ∃ (A : Matrix (Fin 2) (Fin 3) 𝕜) (T Δ : Finset (Fin 3)) (γ : ℝ)
      (y : Fin 2 → 𝕜) (bTilde : Fin 3 → 𝕜),
      Disjoint T Δ ∧ T.Nonempty ∧ Δ.Nonempty ∧ HasFullColRank A (T ∪ Δ) ∧ 0 < γ ∧
      IsUniqueModBpdnSupportMin A T (T ∪ Δ) γ y bTilde ∧
      ((0 : Fin 3 → 𝕜) ∈ subgradL1Compl T bTilde ∧
        genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde =
          vecPairExtend T Δ
            (-((γ : 𝕜) • (blockInvTop A T Δ *ᵥ vecSub Δ (0 : Fin 3 → 𝕜))))
            ((γ : 𝕜) • (blockInvBot A T Δ *ᵥ vecSub Δ (0 : Fin 3 → 𝕜)))) ∧
      (∀ g ∈ subgradL1Compl T bTilde,
        genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde =
          vecPairExtend T Δ
            (-((γ : 𝕜) • (blockInvTop A T Δ *ᵥ vecSub Δ g)))
            ((γ : 𝕜) • (blockInvBot A T Δ *ᵥ vecSub Δ g)) →
        vecSub Δ g = 0 ∧ ‖vecSub Δ g‖ ≠ 1) := by
  let A : Matrix (Fin 2) (Fin 3) 𝕜 := fun i j ↦ if i.1 = j.1 then 1 else 0
  let T : Finset (Fin 3) := {0}
  let Δ : Finset (Fin 3) := {1}
  have hdisj : Disjoint T Δ := by decide
  have hmem : ∀ i : Fin 2, (⟨i.1, by omega⟩ : Fin 3) ∈ T ∪ Δ := by decide
  have hfull : HasFullColRank A (T ∪ Δ) := by
    rw [hasFullColRank_iff]
    intro u v huv
    have heval : ∀ (w : (T ∪ Δ : Finset (Fin 3)) → 𝕜) (i : Fin 2),
        (colSubmatrix A (T ∪ Δ) *ᵥ w) i = w ⟨⟨i.1, by omega⟩, hmem i⟩ := fun w i ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [Finset.sum_eq_single ⟨⟨i.1, by omega⟩, hmem i⟩]
      · simp [A]
      · intro ⟨j, hj⟩ _ hne
        simp [A, show i.1 ≠ j.1 from fun h ↦ hne (Subtype.ext (Fin.ext h.symm))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    ext ⟨j, hj⟩
    have hjlt : j.1 < 2 := by
      rcases Finset.mem_union.mp hj with hjT | hjΔ
      · obtain rfl : j = 0 := Finset.mem_singleton.mp hjT; omega
      · obtain rfl : j = 1 := Finset.mem_singleton.mp hjΔ; omega
    simpa only [heval] using congrFun huv ⟨j.1, hjlt⟩
  have hmin0 : IsUniqueModBpdnSupportMin A T (T ∪ Δ) 1 0 0 := by
    rw [isUniqueModBpdnSupportMin_iff_isModBpdnSupportMin hfull zero_le_one]
    refine ⟨fun _ _ ↦ rfl, fun b _ ↦ ?_⟩
    rw [show modBpdnObj A T 1 (0 : Fin 2 → 𝕜) 0 = 0 by simp [modBpdnObj_def]]
    exact modBpdnObj_nonneg A T zero_le_one 0 b
  have hgenie0 : genieLSOn A (T ∪ Δ) (0 : Fin 2 → 𝕜) = 0 := by simp [genieLSOn_def]
  have h0_eq : genieLSOn A (T ∪ Δ) (0 : Fin 2 → 𝕜) - vecSub (T ∪ Δ) (0 : Fin 3 → 𝕜) =
      vecPairExtend T Δ
        (-((1 : 𝕜) • (blockInvTop A T Δ *ᵥ vecSub Δ (0 : Fin 3 → 𝕜))))
        ((1 : 𝕜) • (blockInvBot A T Δ *ᵥ vecSub Δ (0 : Fin 3 → 𝕜))) := by
    simp [hgenie0, vecPairExtend_def]
  refine ⟨A, T, Δ, 1, 0, 0, hdisj, Finset.singleton_nonempty 0, Finset.singleton_nonempty 1,
    hfull, zero_lt_one, hmin0, ⟨by simp, by simpa using h0_eq⟩, fun g _ heq ↦ ?_⟩
  rw [hgenie0, vecSub_zero, sub_zero] at heq
  have hbot0 : blockInvBot A T Δ *ᵥ vecSub Δ g = 0 := by
    have hsub := congrArg (fun v ↦ vecSub Δ (vecExtend (T ∪ Δ) v)) heq
    rw [vecExtend_zero, vecSub_zero, vecSub_Delta_vecPairExtend hdisj] at hsub
    simpa using hsub.symm
  have hgΔ0 : vecSub Δ g = 0 := by
    rw [blockInvBot_def] at hbot0
    have hmul := congrArg (schurComplMatrix A T Δ *ᵥ ·) hbot0
    rwa [Matrix.mulVec_mulVec, schurComplMatrix_mul_inv hdisj hfull,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  exact ⟨hgΔ0, by rw [hgΔ0, norm_zero]; norm_num⟩

/-- Existence of a subgradient $g \in \partial(\|\tilde{b}_{T^c}\|_1)$ satisfying both the block
representation of $c_{N_e} - \tilde{b}_{N_e}$ and the projected residual identity
$A_{N_e}(c_{N_e} - \tilde{b}_{N_e}) = \gamma M A_\Delta (A_\Delta^H M A_\Delta)^{-1} g_\Delta$. -/
theorem lemma1_exists_subgrad_and_mulVec_sub_eq [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ) {y : I → 𝕜} {bTilde : J → 𝕜}
    (hmin : IsModBpdnSupportMin A T (T ∪ Δ) γ y bTilde) :
    ∃ g ∈ subgradL1Compl T bTilde,
      genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde =
        vecPairExtend T Δ
          (-((γ : 𝕜) • (blockInvTop A T Δ *ᵥ vecSub Δ g)))
          ((γ : 𝕜) • (blockInvBot A T Δ *ᵥ vecSub Δ g)) ∧
      colSubmatrix A (T ∪ Δ) *ᵥ (genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde) =
        (γ : 𝕜) • ((projComplMatrix A T * colSubmatrix A Δ * (schurComplMatrix A T Δ)⁻¹) *ᵥ
          vecSub Δ g) := by
  have hu := (isUniqueModBpdnSupportMin_iff_isModBpdnSupportMin hfull hγ).mpr hmin
  obtain ⟨g, hg, hblock⟩ :=
    (lemma1_unique_support_min_iff_block_subgrad hdisj hfull hγ y hmin.1).mp hu
  refine ⟨g, hg, hblock, ?_⟩
  rw [hblock, ← Matrix.mulVec_smul (blockInvTop A T Δ), ← Matrix.mulVec_smul (blockInvBot A T Δ),
    colSubmatrix_mulVec_blockInv A T Δ ((γ : 𝕜) • vecSub Δ g), Matrix.mulVec_smul]

/-- Computable $\ell_\infty$ matrix norm factor
$\max(\|(A_T^H A_T)^{-1} A_T^H A_\Delta (A_\Delta^H M A_\Delta)^{-1}\|_\infty,
\|(A_\Delta^H M A_\Delta)^{-1}\|_\infty)$ bounding $\|\tilde{b} - c\|_\infty / \gamma$. -/
noncomputable def modBpdnLInfFactor [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) : ℝ :=
  max ‖blockInvTop A T Δ‖ ‖blockInvBot A T Δ‖

/-- Definitional unfolding of `modBpdnLInfFactor`. -/
lemma modBpdnLInfFactor_def [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) :
    modBpdnLInfFactor A T Δ = max ‖blockInvTop A T Δ‖ ‖blockInvBot A T Δ‖ := by
  unfold modBpdnLInfFactor; rfl

lemma modBpdnLInfFactor_nonneg [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) : 0 ≤ modBpdnLInfFactor A T Δ := by
  rw [modBpdnLInfFactor_def]; exact le_max_of_le_right (norm_nonneg _)

/-- Computable $\ell_\infty$ error bound between the support-restricted minimizer $\tilde{b}$ and
the genie-aided least-squares estimate $c$ (in terms of `modBpdnLInfFactor`):
$\|\tilde{b} - c\|_\infty \le \gamma\,\mathrm{modBpdnLInfFactor}(A, T, \Delta)$. -/
theorem lemma1_lInf_bound_factor [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ) {y : I → 𝕜} {bTilde : J → 𝕜}
    (hmin : IsModBpdnSupportMin A T (T ∪ Δ) γ y bTilde) :
    ‖bTilde - genieLS A (T ∪ Δ) y‖ ≤ γ * modBpdnLInfFactor A T Δ := by
  obtain ⟨g, hg, hblock, _⟩ := lemma1_exists_subgrad_and_mulVec_sub_eq hdisj hfull hγ hmin
  have hdiff : bTilde - genieLS A (T ∪ Δ) y =
      -vecExtend (T ∪ Δ) (genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde) := by
    rw [vecExtend_sub, vecExtend_vecSub_eq_self hmin.1, genieLS_def, neg_sub]
  rw [hdiff, norm_neg, norm_vecExtend_eq, hblock, norm_vecPairExtend_eq_max hdisj,
    norm_neg, norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hγ,
    ← mul_max_of_nonneg _ _ hγ, modBpdnLInfFactor_def]
  have hg1 := norm_vecSub_le_one_of_mem_subgradL1Compl hdisj hg
  refine mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) hγ
  · exact (Matrix.linfty_opNorm_mulVec _ _).trans
      ((mul_le_mul_of_nonneg_left hg1 (norm_nonneg _)).trans (mul_one _).le)
  · exact (Matrix.linfty_opNorm_mulVec _ _).trans
      ((mul_le_mul_of_nonneg_left hg1 (norm_nonneg _)).trans (mul_one _).le)

/-- Computable $\ell_\infty$ error bound between the support-restricted minimizer $\tilde{b}$ and
the genie-aided least-squares estimate $c$:
$\|\tilde{b} - c\|_\infty \le \gamma \max(\|(A_T^H A_T)^{-1} A_T^H A_\Delta
(A_\Delta^H M A_\Delta)^{-1}\|_\infty, \|(A_\Delta^H M A_\Delta)^{-1}\|_\infty)$. -/
theorem lemma1_lInf_bound [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ) {y : I → 𝕜} {bTilde : J → 𝕜}
    (hmin : IsModBpdnSupportMin A T (T ∪ Δ) γ y bTilde) :
    ‖bTilde - genieLS A (T ∪ Δ) y‖ ≤
      γ * max
        ‖(gramSubmatrix A T)⁻¹ * (colSubmatrix A T)ᴴ * colSubmatrix A Δ *
          (schurComplMatrix A T Δ)⁻¹‖
        ‖(schurComplMatrix A T Δ)⁻¹‖ := by
  simpa only [modBpdnLInfFactor_def, blockInvTop_def, blockInvBot_def] using
    lemma1_lInf_bound_factor hdisj hfull hγ hmin

/-- Computable $\ell_2$ matrix norm factor
$\sqrt{\|(A_T^H A_T)^{-1} A_T^H A_\Delta (A_\Delta^H M A_\Delta)^{-1}\|_2^2 +
\|(A_\Delta^H M A_\Delta)^{-1}\|_2^2}$ appearing in the $\ell_2$ error bound on
$\|\tilde{b} - c\|_2$. -/
noncomputable def modBpdnL2MatrixFactor [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) : ℝ :=
  Real.sqrt (Matrix.l2OpNorm (blockInvTop A T Δ) ^ 2 + Matrix.l2OpNorm (blockInvBot A T Δ) ^ 2)

/-- Definitional unfolding of `modBpdnL2MatrixFactor`. -/
lemma modBpdnL2MatrixFactor_def [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) :
    modBpdnL2MatrixFactor A T Δ =
      Real.sqrt
        (Matrix.l2OpNorm (blockInvTop A T Δ) ^ 2 + Matrix.l2OpNorm (blockInvBot A T Δ) ^ 2) := by
  unfold modBpdnL2MatrixFactor; rfl

lemma modBpdnL2MatrixFactor_nonneg [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) : 0 ≤ modBpdnL2MatrixFactor A T Δ := by
  rw [modBpdnL2MatrixFactor_def]; exact Real.sqrt_nonneg _

/-- Computable $\ell_2$ error bound between the support-restricted minimizer $\tilde{b}$ and the
genie-aided least-squares estimate $c$ expressed via `modBpdnL2MatrixFactor`. -/
theorem lemma1_l2_computable_bound_factor [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ) {y : I → 𝕜} {bTilde : J → 𝕜}
    (hmin : IsModBpdnSupportMin A T (T ∪ Δ) γ y bTilde) :
    ‖WithLp.toLp 2 (bTilde - genieLS A (T ∪ Δ) y)‖ ≤
      γ * Real.sqrt Δ.card * modBpdnL2MatrixFactor A T Δ := by
  obtain ⟨g, hg, hblock, _⟩ := lemma1_exists_subgrad_and_mulVec_sub_eq hdisj hfull hγ hmin
  set Btop := blockInvTop A T Δ
  set Bbot := blockInvBot A T Δ
  set gΔ := vecSub Δ g
  have hdiff : bTilde - genieLS A (T ∪ Δ) y =
      -vecExtend (T ∪ Δ) (genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde) := by
    rw [vecExtend_sub, vecExtend_vecSub_eq_self hmin.1, genieLS_def, neg_sub]
  have hneg : ‖WithLp.toLp 2 (bTilde - genieLS A (T ∪ Δ) y)‖ =
      ‖WithLp.toLp 2 (genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde)‖ := by
    rw [hdiff, show ‖WithLp.toLp 2 (-vecExtend (T ∪ Δ) _)‖ = ‖WithLp.toLp 2 (vecExtend (T ∪ Δ) _)‖
      from norm_neg (WithLp.toLp 2 _), norm_toLp2_vecExtend]
  rw [hneg, hblock, modBpdnL2MatrixFactor_def]
  have hM_nonneg : 0 ≤ Matrix.l2OpNorm Btop ^ 2 + Matrix.l2OpNorm Bbot ^ 2 := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_toLp2_vecPairExtend_sq hdisj]
  have htop_smul : ‖WithLp.toLp 2 (-((γ : 𝕜) • (Btop *ᵥ gΔ)))‖ =
      γ * ‖WithLp.toLp 2 (Btop *ᵥ gΔ)‖ := by
    change ‖-((γ : 𝕜) • WithLp.toLp 2 (Btop *ᵥ gΔ))‖ = _
    rw [norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hγ]
  have hbot_smul : ‖WithLp.toLp 2 ((γ : 𝕜) • (Bbot *ᵥ gΔ))‖ =
      γ * ‖WithLp.toLp 2 (Bbot *ᵥ gΔ)‖ := by
    change ‖(γ : 𝕜) • WithLp.toLp 2 (Bbot *ᵥ gΔ)‖ = _
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hγ]
  rw [htop_smul, hbot_smul, mul_pow, mul_pow, ← mul_add]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_toLp2_mulVec_le_l2OpNorm Btop gΔ) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_toLp2_mulVec_le_l2OpNorm Bbot gΔ) 2
  have hsum_sq : ‖WithLp.toLp 2 (Btop *ᵥ gΔ)‖ ^ 2 + ‖WithLp.toLp 2 (Bbot *ᵥ gΔ)‖ ^ 2 ≤
      (Matrix.l2OpNorm Btop ^ 2 + Matrix.l2OpNorm Bbot ^ 2) * ‖WithLp.toLp 2 gΔ‖ ^ 2 := by
    linarith [add_le_add h1 h2]
  have hg_sq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_toLp2_vecSub_le_sqrt_card_of_mem_subgradL1Compl hdisj hg) 2
  calc γ ^ 2 * (‖WithLp.toLp 2 (Btop *ᵥ gΔ)‖ ^ 2 + ‖WithLp.toLp 2 (Bbot *ᵥ gΔ)‖ ^ 2)
    _ ≤ γ ^ 2 * ((Matrix.l2OpNorm Btop ^ 2 + Matrix.l2OpNorm Bbot ^ 2) *
          ‖WithLp.toLp 2 gΔ‖ ^ 2) := mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg γ)
    _ ≤ γ ^ 2 * ((Matrix.l2OpNorm Btop ^ 2 + Matrix.l2OpNorm Bbot ^ 2) * (Real.sqrt Δ.card) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_sq hM_nonneg) (sq_nonneg γ)
    _ = (γ * Real.sqrt Δ.card *
          Real.sqrt (Matrix.l2OpNorm Btop ^ 2 + Matrix.l2OpNorm Bbot ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hM_nonneg]; ring

/-- Computable $\ell_2$ error bound between the support-restricted minimizer $\tilde{b}$ and the
genie-aided least-squares estimate $c$:
$\|\tilde{b} - c\|_2 \le \gamma \sqrt{|\Delta|}
\sqrt{\|(A_T^H A_T)^{-1} A_T^H A_\Delta (A_\Delta^H M A_\Delta)^{-1}\|_2^2 +
\|(A_\Delta^H M A_\Delta)^{-1}\|_2^2}$. -/
theorem lemma1_l2_computable_bound [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ) {y : I → 𝕜} {bTilde : J → 𝕜}
    (hmin : IsModBpdnSupportMin A T (T ∪ Δ) γ y bTilde) :
    ‖WithLp.toLp 2 (bTilde - genieLS A (T ∪ Δ) y)‖ ≤
      γ * Real.sqrt Δ.card *
        Real.sqrt
          (Matrix.l2OpNorm
            ((gramSubmatrix A T)⁻¹ * (colSubmatrix A T)ᴴ * colSubmatrix A Δ *
              (schurComplMatrix A T Δ)⁻¹) ^ 2 +
            Matrix.l2OpNorm (schurComplMatrix A T Δ)⁻¹ ^ 2) := by
  simpa only [modBpdnL2MatrixFactor_def, blockInvTop_def, blockInvBot_def] using
    lemma1_l2_computable_bound_factor hdisj hfull hγ hmin

/-- Spectral norm upper bound on `modBpdnL2MatrixFactor` under RIP and restricted orthogonality:
$\sqrt{\|(A_T^H A_T)^{-1} A_T^H A_\Delta (A_\Delta^H M A_\Delta)^{-1}\|_2^2 +
\|(A_\Delta^H M A_\Delta)^{-1}\|_2^2} \le
\sqrt{\frac{\theta_{|T|, |\Delta|}^2}{(1 - \delta_{|T|})^2} + 1} \cdot
\frac{1}{1 - \delta_{|\Delta|} - \theta_{|T|, |\Delta|}^2 / (1 - \delta_{|T|})}$. -/
theorem modBpdnL2MatrixFactor_le_rip [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} {δT δΔ θ : ℝ}
    (hdisj : Disjoint T Δ) (hAT : Matrix.IsRCLikeRestrictedIsometry A T.card δT)
    (hAΔ : Matrix.IsRCLikeRestrictedIsometry A Δ.card δΔ)
    (hθ : Matrix.IsRCLikeRestrictedOrthogonal A T.card Δ.card θ) (hδT : δT < 1)
    (hdenom : 0 < 1 - δΔ - θ ^ 2 / (1 - δT)) :
    modBpdnL2MatrixFactor A T Δ ≤
      Real.sqrt (θ ^ 2 / (1 - δT) ^ 2 + 1) * (1 / (1 - δΔ - θ ^ 2 / (1 - δT))) := by
  set d := 1 / (1 - δΔ - θ ^ 2 / (1 - δT))
  have htop_sq : Matrix.l2OpNorm (blockInvTop A T Δ) ^ 2 ≤ (θ ^ 2 / (1 - δT) ^ 2) * d ^ 2 := by
    have h := pow_le_pow_left₀ (Matrix.l2OpNorm_nonneg _)
      (l2OpNorm_blockInvTop_le hdisj hAT hAΔ hθ hδT hdenom) 2
    rwa [mul_pow, div_pow] at h
  have hbot_sq : Matrix.l2OpNorm (blockInvBot A T Δ) ^ 2 ≤ d ^ 2 := by
    rw [blockInvBot_def]
    exact pow_le_pow_left₀ (Matrix.l2OpNorm_nonneg _)
      (l2OpNorm_schurComplMatrix_inv_le hdisj hAT hAΔ hθ hδT hdenom) 2
  rw [modBpdnL2MatrixFactor_def]
  conv_rhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ d), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- RIP and restricted-orthogonality $\ell_2$ error bound between the support-restricted minimizer
$\tilde{b}$ and the genie-aided least-squares estimate $c$:
$\|\tilde{b} - c\|_2 \le \gamma \sqrt{|\Delta|}
\sqrt{\frac{\theta_{|T|, |\Delta|}^2}{(1 - \delta_{|T|})^2} + 1} \cdot
\frac{1}{1 - \delta_{|\Delta|} - \theta_{|T|, |\Delta|}^2 / (1 - \delta_{|T|})}$. -/
theorem lemma1_l2_rip_bound [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} {δT δΔ θ γ : ℝ} {y : I → 𝕜} {bTilde : J → 𝕜}
    (hdisj : Disjoint T Δ) (hAT : Matrix.IsRCLikeRestrictedIsometry A T.card δT)
    (hAΔ : Matrix.IsRCLikeRestrictedIsometry A Δ.card δΔ)
    (hθ : Matrix.IsRCLikeRestrictedOrthogonal A T.card Δ.card θ) (hδT : δT < 1)
    (hdenom : 0 < 1 - δΔ - θ ^ 2 / (1 - δT)) (hγ : 0 ≤ γ)
    (hmin : IsModBpdnSupportMin A T (T ∪ Δ) γ y bTilde) :
    ‖WithLp.toLp 2 (bTilde - genieLS A (T ∪ Δ) y)‖ ≤
      γ * Real.sqrt Δ.card *
        Real.sqrt (θ ^ 2 / (1 - δT) ^ 2 + 1) * (1 / (1 - δΔ - θ ^ 2 / (1 - δT))) := by
  classical
  have hfull := hasFullColRank_union_of_rip_schur hdisj hAT hAΔ hθ hδT hdenom
  calc ‖WithLp.toLp 2 (bTilde - genieLS A (T ∪ Δ) y)‖
    _ ≤ γ * Real.sqrt Δ.card * modBpdnL2MatrixFactor A T Δ :=
        lemma1_l2_computable_bound_factor hdisj hfull hγ hmin
    _ ≤ γ * Real.sqrt Δ.card *
          (Real.sqrt (θ ^ 2 / (1 - δT) ^ 2 + 1) * (1 / (1 - δΔ - θ ^ 2 / (1 - δT)))) :=
        mul_le_mul_of_nonneg_left
          (modBpdnL2MatrixFactor_le_rip hdisj hAT hAΔ hθ hδT hdenom)
          (mul_nonneg hγ (Real.sqrt_nonneg _))
    _ = _ := by ring

end SubgradientAndLemma1

end Papers.arxiv_0910_1623
