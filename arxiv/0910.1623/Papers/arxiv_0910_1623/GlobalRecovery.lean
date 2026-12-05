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

public import Papers.arxiv_0910_1623.RestrictedMinimizer

/-!
# Global Optimality Sufficient Condition and Modified-BPDN Reconstruction Error Bounds

This module formalizes the perturbation analysis of Appendix B ($L(\tilde{b} + h) - L(\tilde{b})$
under support splitting $h = u + v$), the direct and tight off-support correlation conditions,
the Exact Recovery Condition (ERC) sufficient condition for the support-restricted minimizer
$\tilde{b}$ on $N_e = T \cup \Delta$ to be the unique global minimizer of $L(b)$, and the
resulting $\ell_\infty$ and $\ell_2$ (computable and RIP-based) reconstruction error bounds on
$\|\tilde{b} - x\|$ over arbitrary `[RCLike 𝕜]` ($\mathbb{R}$ or $\mathbb{C}$).

## Main declarations

- **Perturbation decomposition and Appendix B objective expansion**:
  `Papers.arxiv_0910_1623.onSupportPart`, `Papers.arxiv_0910_1623.offSupportPart`,
  `Papers.arxiv_0910_1623.onSupportPart_add_offSupportPart`,
  `Papers.arxiv_0910_1623.norm_onSupportPart_le`,
  `Papers.arxiv_0910_1623.vecL1NormCompl_eq_norm_toLp1_of_eq_zero_on`,
  `Papers.arxiv_0910_1623.vecL1NormCompl_add_of_support_split`,
  `Papers.arxiv_0910_1623.norm_toLp2_residual_perturbation_split`,
  `Papers.arxiv_0910_1623.modBpdnObj_perturbation_sub_eq`,
  `Papers.arxiv_0910_1623.maxOffSupportCorr`,
  `Papers.arxiv_0910_1623.norm_dotProduct_star_colVec_le_maxOffSupportCorr`,
  `Papers.arxiv_0910_1623.norm_dotProduct_star_mulVec_le_maxOffSupportCorr`,
  `Papers.arxiv_0910_1623.norm_dotProduct_star_mulVec_le_linfty_opNorm`,
  `Papers.arxiv_0910_1623.modBpdnObj_perturbation_sub_ge`,
  `Papers.arxiv_0910_1623.exists_delta_pos_modBpdnObj_add_gt_of_direct_cond`,
  `Papers.arxiv_0910_1623.isUniqueModBpdnGlobalMin_of_local_strict_min`,
  `Papers.arxiv_0910_1623.isUniqueModBpdnGlobalMin_of_direct_cond`.
- **Off-support ERC quantity, Lemma 2, and Theorem 1**:
  `Papers.arxiv_0910_1623.offSupportERCVec`, `Papers.arxiv_0910_1623.maxOffSupportERC`,
  `Papers.arxiv_0910_1623.norm_toLp1_offSupportERCVec_le_maxOffSupportERC`,
  `Papers.arxiv_0910_1623.dotProduct_star_sub_mulVec_colVec_eq`,
  `Papers.arxiv_0910_1623.norm_dotProduct_star_sub_mulVec_colVec_le`,
  `Papers.arxiv_0910_1623.isUniqueModBpdnGlobalMin_of_tight_cond`,
  `Papers.arxiv_0910_1623.maxOffSupportCorr_sub_genieLS_eq_norm`,
  `Papers.arxiv_0910_1623.norm_dotProduct_star_offSupportERCVec_le`,
  `Papers.arxiv_0910_1623.lemma2_unique_global_minimizer`,
  `Papers.arxiv_0910_1623.lemma2_restrictedModBpdnMin_isUniqueModBpdnGlobalMin`,
  `Papers.arxiv_0910_1623.theorem1_part1_unique_global_minimizer`,
  `Papers.arxiv_0910_1623.theorem1_part2_lInf_bound`,
  `Papers.arxiv_0910_1623.theorem1_part2_l2_computable_bound`,
  `Papers.arxiv_0910_1623.theorem1_part2_l2_rip_bound`,
  `Papers.arxiv_0910_1623.theorem1_modBpdn_recovery`.

## Source correspondence

Corresponds to `ModifiedBPDN.tex`:
- Appendix B (lines 256–338, equations (17)–(27)): `onSupportPart`, `offSupportPart`,
  `vecL1NormCompl_add_of_support_split`, `norm_toLp2_residual_perturbation_split`,
  `modBpdnObj_perturbation_sub_eq`, `maxOffSupportCorr`,
  `norm_dotProduct_star_mulVec_le_maxOffSupportCorr`,
  `norm_dotProduct_star_mulVec_le_linfty_opNorm`, `modBpdnObj_perturbation_sub_ge`,
  `exists_delta_pos_modBpdnObj_add_gt_of_direct_cond`,
  `isUniqueModBpdnGlobalMin_of_local_strict_min`, `isUniqueModBpdnGlobalMin_of_direct_cond`,
  `offSupportERCVec`, `maxOffSupportERC`, `dotProduct_star_sub_mulVec_colVec_eq`,
  `norm_dotProduct_star_sub_mulVec_colVec_le`, `isUniqueModBpdnGlobalMin_of_tight_cond`,
  `maxOffSupportCorr_sub_genieLS_eq_norm`, `norm_dotProduct_star_offSupportERCVec_le`.
- Section II-B (lines 95–128, Lemma 2, Theorem 1, and equations (7)–(10)):
  `lemma2_unique_global_minimizer`, `lemma2_restrictedModBpdnMin_isUniqueModBpdnGlobalMin`,
  `theorem1_part1_unique_global_minimizer`, `theorem1_part2_lInf_bound`,
  `theorem1_part2_l2_computable_bound`, `theorem1_part2_l2_rip_bound`,
  `theorem1_modBpdn_recovery`.

## Formalization notes

See `Papers/arxiv_0910_1623/README.md` (`## Formalization Notes`) for the explicit RIP/ROC
domain-positivity hypotheses in `theorem1_part2_l2_rip_bound` and the standing convexity guard
$\gamma \ge 0$.
-/

public section

open scoped Matrix Matrix.Norms.Operator NNReal ENNReal

namespace Papers.arxiv_0910_1623

/-! ### 1. Perturbation Decomposition and Appendix B Objective Expansion -/

section PerturbationExpansion

variable {𝕜 I J : Type*} [RCLike 𝕜]

private lemma norm_dotProduct_star_le_norm_mul_l1 {α : Type*} [Fintype α]
    (a b : α → 𝕜) :
    ‖dotProduct (star a) b‖ ≤ ‖a‖ * ‖WithLp.toLp 1 b‖ := by
  rw [dotProduct, PiLp.norm_eq_of_L1, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Pi.star_apply, norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (norm_nonneg (b i))

private lemma norm_dotProduct_star_le_l1_mul_norm {α : Type*} [Fintype α]
    (a b : α → 𝕜) :
    ‖dotProduct (star a) b‖ ≤ ‖WithLp.toLp 1 a‖ * ‖b‖ := by
  rw [dotProduct, PiLp.norm_eq_of_L1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Pi.star_apply, norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm b i) (norm_nonneg (a i))

/-- Support-restricted component $u = [h_{N_e}^T \ \mathbf{0}_{N_e^c}^T]^T$ of a perturbation
$h \in \mathbb{k}^J$ on $N_e$. -/
def onSupportPart [DecidableEq J] (Ne : Finset J) (h : J → 𝕜) : J → 𝕜 :=
  vecExtend Ne (vecSub Ne h)

/-- Definitional unfolding of `onSupportPart`. -/
lemma onSupportPart_def [DecidableEq J] (Ne : Finset J) (h : J → 𝕜) :
    onSupportPart Ne h = vecExtend Ne (vecSub Ne h) := by
  unfold onSupportPart; rfl

@[simp, grind =]
lemma onSupportPart_apply_of_mem [DecidableEq J] {Ne : Finset J} (h : J → 𝕜) {j : J}
    (hj : j ∈ Ne) : onSupportPart Ne h j = h j := by
  rw [onSupportPart_def, vecExtend_apply_of_mem _ hj, vecSub_apply]

@[simp, grind =]
lemma onSupportPart_apply_of_notMem [DecidableEq J] {Ne : Finset J} (h : J → 𝕜) {j : J}
    (hj : j ∉ Ne) : onSupportPart Ne h j = 0 := by
  rw [onSupportPart_def, vecExtend_apply_of_notMem _ hj]

lemma onSupportPart_eq_zero_of_notMem [DecidableEq J] (Ne : Finset J) (h : J → 𝕜) :
    ∀ j ∉ Ne, onSupportPart Ne h j = 0 := fun _ hj ↦ onSupportPart_apply_of_notMem h hj

/-- Off-support component $v = [\mathbf{0}_{N_e}^T \ h_{N_e^c}^T]^T$ of a perturbation
$h \in \mathbb{k}^J$ outside $N_e$. -/
def offSupportPart [DecidableEq J] (Ne : Finset J) (h : J → 𝕜) : J → 𝕜 :=
  fun j ↦ if j ∈ Ne then 0 else h j

/-- Definitional unfolding of `offSupportPart`. -/
lemma offSupportPart_def [DecidableEq J] (Ne : Finset J) (h : J → 𝕜) :
    offSupportPart Ne h = fun j ↦ if j ∈ Ne then 0 else h j := by
  unfold offSupportPart; rfl

@[simp, grind =]
lemma offSupportPart_apply_of_mem [DecidableEq J] {Ne : Finset J} (h : J → 𝕜) {j : J}
    (hj : j ∈ Ne) : offSupportPart Ne h j = 0 := by
  rw [offSupportPart_def]; simp [hj]

@[simp, grind =]
lemma offSupportPart_apply_of_notMem [DecidableEq J] {Ne : Finset J} (h : J → 𝕜) {j : J}
    (hj : j ∉ Ne) : offSupportPart Ne h j = h j := by
  rw [offSupportPart_def]; simp [hj]

lemma offSupportPart_eq_zero_of_mem [DecidableEq J] (Ne : Finset J) (h : J → 𝕜) :
    ∀ j ∈ Ne, offSupportPart Ne h j = 0 := fun _ hj ↦ offSupportPart_apply_of_mem h hj

/-- Perturbation support decomposition $h = u + v$ with $\mathrm{supp}(u) \subseteq N_e$ and
$\mathrm{supp}(v) \subseteq N_e^c$. -/
theorem onSupportPart_add_offSupportPart [DecidableEq J] (Ne : Finset J) (h : J → 𝕜) :
    onSupportPart Ne h + offSupportPart Ne h = h := by
  ext j
  by_cases hj : j ∈ Ne <;> simp [hj]

/-- The support-restricted perturbation $u = \mathrm{onSupportPart}\,N_e\,h$ satisfies
$\|u\|_\infty \le \|h\|_\infty$. -/
theorem norm_onSupportPart_le [Fintype J] [DecidableEq J] (Ne : Finset J) (h : J → 𝕜) :
    ‖onSupportPart Ne h‖ ≤ ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr fun j ↦ ?_
  by_cases hj : j ∈ Ne
  · rw [onSupportPart_apply_of_mem h hj]; exact norm_le_pi_norm h j
  · rw [onSupportPart_apply_of_notMem h hj, norm_zero]; exact norm_nonneg h

/-- When $T \subseteq N_e$ and $v$ vanishes on $N_e$ ($\mathrm{supp}(v) \subseteq N_e^c \subseteq
T^c$), the inactive $\ell_1$ penalty $\|v_{T^c}\|_1$ equals the full $\ell_1$ norm $\|v\|_1$. -/
theorem vecL1NormCompl_eq_norm_toLp1_of_eq_zero_on [Fintype J] [DecidableEq J]
    {T Ne : Finset J} (hT : T ⊆ Ne) {v : J → 𝕜} (hv : ∀ j ∈ Ne, v j = 0) :
    vecL1NormCompl T v = ‖WithLp.toLp 1 v‖ := by
  rw [vecL1NormCompl_eq_sum, PiLp.norm_eq_of_L1, ← Finset.sum_add_sum_compl T (fun j ↦ ‖v j‖)]
  have h0 : ∑ j ∈ T, ‖v j‖ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hv j (hT hj), norm_zero]
  rw [h0, zero_add]

/-- Disjoint-support additivity of the complement $\ell_1$ seminorm (Appendix B, equation (19)):
if $w$ is supported on $N_e$ and $v$ is supported on $N_e^c$, then
$\|(w + v)_{T^c}\|_1 = \|w_{T^c}\|_1 + \|v_{T^c}\|_1$. -/
theorem vecL1NormCompl_add_of_support_split [Fintype J] [DecidableEq J] (T : Finset J)
    {Ne : Finset J} {w v : J → 𝕜} (hw : ∀ j ∉ Ne, w j = 0) (hv : ∀ j ∈ Ne, v j = 0) :
    vecL1NormCompl T (w + v) = vecL1NormCompl T w + vecL1NormCompl T v := by
  rw [vecL1NormCompl_eq_sum, vecL1NormCompl_eq_sum, vecL1NormCompl_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ Ne
  · simp [hv j hj]
  · simp [hw j hj]

/-- Perturbed residual squared-norm expansion (Appendix B, equation (18)):
$\|y - A(\tilde{b} + u) - A v\|_2^2 = \|y - A(\tilde{b} + u)\|_2^2 + \|A v\|_2^2 -
2 \mathrm{Re}\langle y - A\tilde{b}, A v\rangle +
2 \mathrm{Re}\langle A u, A v\rangle$. -/
theorem norm_toLp2_residual_perturbation_split [Fintype I] [Fintype J]
    (A : Matrix I J 𝕜) (y : I → 𝕜) (bTilde u v : J → 𝕜) :
    ‖WithLp.toLp 2 (y - A *ᵥ (bTilde + u) - A *ᵥ v)‖ ^ 2 =
      ‖WithLp.toLp 2 (y - A *ᵥ (bTilde + u))‖ ^ 2 + ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 -
        2 * RCLike.re (dotProduct (star (y - A *ᵥ bTilde)) (A *ᵥ v)) +
        2 * RCLike.re (dotProduct (star (A *ᵥ u)) (A *ᵥ v)) := by
  rw [norm_toLp2_sub_sq (y - A *ᵥ (bTilde + u)) (A *ᵥ v)]
  have hsub : y - A *ᵥ (bTilde + u) = (y - A *ᵥ bTilde) - A *ᵥ u := by
    rw [Matrix.mulVec_add]; abel
  have hdot : dotProduct (star (y - A *ᵥ (bTilde + u))) (A *ᵥ v) =
      dotProduct (star (y - A *ᵥ bTilde)) (A *ᵥ v) - dotProduct (star (A *ᵥ u)) (A *ᵥ v) := by
    rw [hsub, star_sub, sub_dotProduct]
  rw [hdot, map_sub]
  ring

/-- Objective perturbation difference expansion (Appendix B, equations (17) and (20)):
for $\tilde{b}, u$ supported on $N_e$ and $v$ supported on $N_e^c$,
$L(\tilde{b} + u + v) - L(\tilde{b}) = (L(\tilde{b} + u) - L(\tilde{b})) +
\frac{1}{2}\|A v\|_2^2 - \mathrm{Re}\langle y - A\tilde{b}, A v\rangle +
\mathrm{Re}\langle A u, A v\rangle + \gamma \|v_{T^c}\|_1$. -/
theorem modBpdnObj_perturbation_sub_eq [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) {Ne : Finset J} (γ : ℝ) (y : I → 𝕜)
    {bTilde u v : J → 𝕜} (hb : ∀ j ∉ Ne, bTilde j = 0) (hu : ∀ j ∉ Ne, u j = 0)
    (hv : ∀ j ∈ Ne, v j = 0) :
    modBpdnObj A T γ y (bTilde + (u + v)) - modBpdnObj A T γ y bTilde =
      (modBpdnObj A T γ y (bTilde + u) - modBpdnObj A T γ y bTilde) +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 -
        RCLike.re (dotProduct (star (y - A *ᵥ bTilde)) (A *ᵥ v)) +
        RCLike.re (dotProduct (star (A *ᵥ u)) (A *ᵥ v)) +
        γ * vecL1NormCompl T v := by
  have hbu : ∀ j ∉ Ne, (bTilde + u) j = 0 := fun j hj ↦ by simp [hb j hj, hu j hj]
  have hadd : bTilde + (u + v) = (bTilde + u) + v := (add_assoc bTilde u v).symm
  have hres : y - A *ᵥ (bTilde + (u + v)) = y - A *ᵥ (bTilde + u) - A *ᵥ v := by
    rw [hadd, Matrix.mulVec_add]; abel
  have hl1 : vecL1NormCompl T (bTilde + (u + v)) =
      vecL1NormCompl T (bTilde + u) + vecL1NormCompl T v := by
    rw [hadd]
    exact vecL1NormCompl_add_of_support_split T hbu hv
  rw [modBpdnObj_def A T γ y (bTilde + (u + v)), modBpdnObj_def A T γ y (bTilde + u),
    modBpdnObj_def A T γ y bTilde, hres,
    norm_toLp2_residual_perturbation_split A y bTilde u v, hl1]
  ring

/-- Maximum off-support correlation $\max_{\omega \notin N_e} |\langle A_\omega, r\rangle| =
\|A_{N_e^c}^H r\|_\infty$ between a residual vector $r \in \mathbb{k}^I$ and columns of $A$
outside $N_e$. -/
noncomputable def maxOffSupportCorr [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (r : I → 𝕜) : ℝ :=
  ‖vecSub Neᶜ (Aᴴ *ᵥ r)‖

/-- Definitional unfolding of `maxOffSupportCorr`. -/
lemma maxOffSupportCorr_def [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (r : I → 𝕜) :
    maxOffSupportCorr A Ne r = ‖vecSub Neᶜ (Aᴴ *ᵥ r)‖ := by
  unfold maxOffSupportCorr; rfl

lemma maxOffSupportCorr_nonneg [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (r : I → 𝕜) :
    0 ≤ maxOffSupportCorr A Ne r := by
  rw [maxOffSupportCorr_def]; exact norm_nonneg _

/-- For every $\omega \notin N_e$, $|\langle A_\omega, r\rangle| \le
\mathrm{maxOffSupportCorr}\,A\,N_e\,r$. -/
theorem norm_dotProduct_star_colVec_le_maxOffSupportCorr [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (Ne : Finset J) (r : I → 𝕜) {ω : J} (hω : ω ∉ Ne) :
    ‖dotProduct (star (colVec A ω)) r‖ ≤ maxOffSupportCorr A Ne r := by
  rw [← conjTranspose_mulVec_apply, maxOffSupportCorr_def]
  simpa only [vecSub_apply] using
    norm_le_pi_norm (vecSub Neᶜ (Aᴴ *ᵥ r)) ⟨ω, Finset.mem_compl.mpr hω⟩

/-- Upper-bound characterization of `maxOffSupportCorr`: for $C \ge 0$,
$\max_{\omega \notin N_e} |\langle A_\omega, r\rangle| \le C$ if and only if
$|\langle A_\omega, r\rangle| \le C$ for every $\omega \notin N_e$. -/
theorem maxOffSupportCorr_le_iff [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} {r : I → 𝕜} {C : ℝ} (hC : 0 ≤ C) :
    maxOffSupportCorr A Ne r ≤ C ↔ ∀ ω ∉ Ne, ‖dotProduct (star (colVec A ω)) r‖ ≤ C := by
  rw [maxOffSupportCorr_def, pi_norm_le_iff_of_nonneg hC]
  refine ⟨fun h ω hω ↦ ?_, fun h ⟨ω, hω⟩ ↦ ?_⟩
  · rw [← conjTranspose_mulVec_apply]
    simpa only [vecSub_apply] using h ⟨ω, Finset.mem_compl.mpr hω⟩
  · rw [vecSub_apply, conjTranspose_mulVec_apply]
    exact h ω (Finset.mem_compl.mp hω)

/-- Strict upper-bound characterization of `maxOffSupportCorr`: for $C > 0$,
$\max_{\omega \notin N_e} |\langle A_\omega, r\rangle| < C$ if and only if
$|\langle A_\omega, r\rangle| < C$ for every $\omega \notin N_e$. -/
theorem maxOffSupportCorr_lt_iff [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} {r : I → 𝕜} {C : ℝ} (hC : 0 < C) :
    maxOffSupportCorr A Ne r < C ↔ ∀ ω ∉ Ne, ‖dotProduct (star (colVec A ω)) r‖ < C := by
  refine ⟨fun h ω hω ↦ (norm_dotProduct_star_colVec_le_maxOffSupportCorr A Ne r hω).trans_lt h,
    fun h ↦ ?_⟩
  by_cases hne : (Neᶜ : Finset J).Nonempty
  · have hsup : ∃ ω ∈ Neᶜ, maxOffSupportCorr A Ne r = ‖dotProduct (star (colVec A ω)) r‖ := by
      have huniv : (Finset.univ : Finset (Neᶜ : Finset J)).Nonempty := by
        obtain ⟨ω, hω⟩ := hne
        exact ⟨⟨ω, hω⟩, Finset.mem_univ _⟩
      obtain ⟨⟨ω, hω⟩, _, hmax⟩ :=
        Finset.exists_mem_eq_sup Finset.univ huniv (fun k : (Neᶜ : Finset J) ↦ ‖(Aᴴ *ᵥ r) k.1‖₊)
      refine ⟨ω, hω, ?_⟩
      rw [maxOffSupportCorr_def, Pi.norm_def]
      have hcongr : (Finset.univ.sup fun j : (Neᶜ : Finset J) ↦ ‖vecSub Neᶜ (Aᴴ *ᵥ r) j‖₊) =
          ‖(Aᴴ *ᵥ r) ω‖₊ := by
        simpa only [vecSub_apply] using hmax
      rw [hcongr, coe_nnNorm, conjTranspose_mulVec_apply]
    obtain ⟨ω, hω, heq⟩ := hsup
    rw [heq]
    exact h ω (Finset.mem_compl.mp hω)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : maxOffSupportCorr A Ne r ≤ 0 :=
      (maxOffSupportCorr_le_iff le_rfl).mpr fun ω hω ↦ by
        exfalso
        have : ω ∈ (∅ : Finset J) := hne ▸ Finset.mem_compl.mpr hω
        exact Finset.notMem_empty ω this
    exact h0.trans_lt hC

/-- Off-support residual correlation bound (Appendix B, lines 290–298 and equation (21)):
for any $v \in \mathbb{k}^J$ vanishing on $N_e$,
$|\langle r, A v\rangle| \le \max_{\omega \notin N_e} |\langle A_\omega, r\rangle| \, \|v\|_1$.
-/
theorem norm_dotProduct_star_mulVec_le_maxOffSupportCorr [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) {Ne : Finset J} (r : I → 𝕜) {v : J → 𝕜}
    (hv : ∀ j ∈ Ne, v j = 0) :
    ‖dotProduct (star r) (A *ᵥ v)‖ ≤ maxOffSupportCorr A Ne r * ‖WithLp.toLp 1 v‖ := by
  have hsplit : dotProduct (star r) (A *ᵥ v) = ∑ ω ∈ Neᶜ, star ((Aᴴ *ᵥ r) ω) * v ω := by
    rw [dotProduct_star_mulVec, dotProduct]
    simp only [Pi.star_apply]
    rw [← Finset.sum_add_sum_compl Ne (fun ω ↦ star ((Aᴴ *ᵥ r) ω) * v ω)]
    have h0 : ∑ ω ∈ Ne, star ((Aᴴ *ᵥ r) ω) * v ω = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ by rw [hv ω hω, mul_zero]
    rw [h0, zero_add]
  have hv_norm : ‖WithLp.toLp 1 v‖ = ∑ ω ∈ Neᶜ, ‖v ω‖ := by
    rw [PiLp.norm_eq_of_L1, ← Finset.sum_add_sum_compl Ne (fun ω ↦ ‖v ω‖)]
    have h0 : ∑ ω ∈ Ne, ‖v ω‖ = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ by rw [hv ω hω, norm_zero]
    rw [h0, zero_add]
  rw [hsplit, hv_norm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω hω ↦ ?_)
  rw [norm_mul, norm_star, conjTranspose_mulVec_apply]
  exact mul_le_mul_of_nonneg_right
    (norm_dotProduct_star_colVec_le_maxOffSupportCorr A Ne r (Finset.mem_compl.mp hω))
    (norm_nonneg (v ω))

/-- Cross-term correlation bound (Appendix B, equation (22)):
$|\langle A u, A v\rangle| \le \|A^H A u\|_\infty \|v\|_1 \le
\|u\|_\infty \|A^H A\|_\infty \|v\|_1$. -/
theorem norm_dotProduct_star_mulVec_le_linfty_opNorm [Fintype I] [Fintype J]
    (A : Matrix I J 𝕜) (u v : J → 𝕜) :
    ‖dotProduct (star (A *ᵥ u)) (A *ᵥ v)‖ ≤
      ‖(Aᴴ * A) *ᵥ u‖ * ‖WithLp.toLp 1 v‖ ∧
    ‖(Aᴴ * A) *ᵥ u‖ * ‖WithLp.toLp 1 v‖ ≤
      ‖u‖ * ‖Aᴴ * A‖ * ‖WithLp.toLp 1 v‖ := by
  have hdot : dotProduct (star (A *ᵥ u)) (A *ᵥ v) = dotProduct (star ((Aᴴ * A) *ᵥ u)) v := by
    rw [dotProduct_star_mulVec, Matrix.mulVec_mulVec]
  refine ⟨?_, ?_⟩
  · rw [hdot]
    exact norm_dotProduct_star_le_norm_mul_l1 ((Aᴴ * A) *ᵥ u) v
  · rw [mul_comm ‖u‖ ‖Aᴴ * A‖]
    exact mul_le_mul_of_nonneg_right
      (Matrix.linfty_opNorm_mulVec (Aᴴ * A) u)
      (norm_nonneg (WithLp.toLp 1 v))

/-- Objective perturbation lower bound (Appendix B, equation (23)):
if $\tilde{b}$ minimizes $L(b)$ on $N_e$, $T \subseteq N_e$, $\mathrm{supp}(u) \subseteq N_e$ with
$\|u\|_\infty \le \delta$, and $\mathrm{supp}(v) \subseteq N_e^c$, then
$L(\tilde{b} + u + v) - L(\tilde{b}) \ge (L(\tilde{b} + u) - L(\tilde{b})) +
\big(\gamma - \max_{\omega \notin N_e} |\langle A_\omega, y - A\tilde{b}\rangle| -
\delta \|A^H A\|_\infty\big) \|v\|_1 \ge
\big(\gamma - \max_{\omega \notin N_e} |\langle A_\omega, y - A\tilde{b}\rangle| -
\delta \|A^H A\|_\infty\big) \|v\|_1$. -/
theorem modBpdnObj_perturbation_sub_ge [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Ne : Finset J} (hT : T ⊆ Ne) {γ δ : ℝ} {y : I → 𝕜}
    {bTilde u v : J → 𝕜} (hmin : IsModBpdnSupportMin A T Ne γ y bTilde)
    (hu : ∀ j ∉ Ne, u j = 0) (hv : ∀ j ∈ Ne, v j = 0) (hu_norm : ‖u‖ ≤ δ) :
    (modBpdnObj A T γ y (bTilde + u) - modBpdnObj A T γ y bTilde) +
        (γ - maxOffSupportCorr A Ne (y - A *ᵥ bTilde) -
          δ * ‖Aᴴ * A‖) * ‖WithLp.toLp 1 v‖ ≤
      modBpdnObj A T γ y (bTilde + (u + v)) - modBpdnObj A T γ y bTilde ∧
    (γ - maxOffSupportCorr A Ne (y - A *ᵥ bTilde) -
        δ * ‖Aᴴ * A‖) * ‖WithLp.toLp 1 v‖ ≤
      modBpdnObj A T γ y (bTilde + (u + v)) - modBpdnObj A T γ y bTilde := by
  rw [isModBpdnSupportMin_def] at hmin
  have hexp := modBpdnObj_perturbation_sub_eq A T γ y hmin.1 hu hv
  have hvl1 : vecL1NormCompl T v = ‖WithLp.toLp 1 v‖ :=
    vecL1NormCompl_eq_norm_toLp1_of_eq_zero_on hT hv
  have hcorr1 : RCLike.re (dotProduct (star (y - A *ᵥ bTilde)) (A *ᵥ v)) ≤
      maxOffSupportCorr A Ne (y - A *ᵥ bTilde) * ‖WithLp.toLp 1 v‖ :=
    ((le_abs_self _).trans (RCLike.abs_re_le_norm _)).trans
      (norm_dotProduct_star_mulVec_le_maxOffSupportCorr A (y - A *ᵥ bTilde) hv)
  have hcorr2 : -(δ * ‖Aᴴ * A‖ * ‖WithLp.toLp 1 v‖) ≤
      RCLike.re (dotProduct (star (A *ᵥ u)) (A *ᵥ v)) := by
    obtain ⟨h1, h2⟩ := norm_dotProduct_star_mulVec_le_linfty_opNorm A u v
    have h3 : ‖u‖ * ‖Aᴴ * A‖ * ‖WithLp.toLp 1 v‖ ≤
        δ * ‖Aᴴ * A‖ * ‖WithLp.toLp 1 v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _))
        (norm_nonneg (WithLp.toLp 1 v))
    exact neg_le_of_abs_le ((RCLike.abs_re_le_norm _).trans ((h1.trans h2).trans h3))
  have hAv_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 := by positivity
  have hbu_supp : ∀ j ∉ Ne, (bTilde + u) j = 0 := fun j hj ↦ by simp [hmin.1 j hj, hu j hj]
  have hmin_ge : 0 ≤ modBpdnObj A T γ y (bTilde + u) - modBpdnObj A T γ y bTilde :=
    sub_nonneg.mpr (hmin.2 (bTilde + u) hbu_supp)
  have hfirst :
      (modBpdnObj A T γ y (bTilde + u) - modBpdnObj A T γ y bTilde) +
        (γ - maxOffSupportCorr A Ne (y - A *ᵥ bTilde) -
          δ * ‖Aᴴ * A‖) * ‖WithLp.toLp 1 v‖ ≤
      modBpdnObj A T γ y (bTilde + (u + v)) - modBpdnObj A T γ y bTilde := by
    rw [hexp, hvl1]
    linarith
  exact ⟨hfirst, (le_add_of_nonneg_left hmin_ge).trans hfirst⟩

/-- Local strict optimality on an $\ell_\infty$-ball around $\tilde{b}$ under the direct condition
$\max_{\omega \notin N_e} |\langle A_\omega, y - A\tilde{b}\rangle| < \gamma$ (Appendix B,
lines 261–263 and equation (24)): there exists $\delta > 0$ such that
$L(\tilde{b} + h) - L(\tilde{b}) > 0$ for every nonzero $h \in \mathbb{k}^J$ with
$\|h\|_\infty \le \delta$. -/
theorem exists_delta_pos_modBpdnObj_add_gt_of_direct_cond [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Ne : Finset J} (hT : T ⊆ Ne) (hfull : HasFullColRank A Ne)
    {γ : ℝ} {y : I → 𝕜} {bTilde : J → 𝕜} (hmin : IsModBpdnSupportMin A T Ne γ y bTilde)
    (hdirect : maxOffSupportCorr A Ne (y - A *ᵥ bTilde) < γ) :
    ∃ δ > 0, ∀ h : J → 𝕜, h ≠ 0 → ‖h‖ ≤ δ →
      0 < modBpdnObj A T γ y (bTilde + h) - modBpdnObj A T γ y bTilde := by
  have hγ : 0 ≤ γ := (maxOffSupportCorr_nonneg A Ne (y - A *ᵥ bTilde)).trans hdirect.le
  set gap : ℝ := γ - maxOffSupportCorr A Ne (y - A *ᵥ bTilde)
  have hgap_pos : 0 < gap := sub_pos.mpr hdirect
  set Mnorm : ℝ := ‖Aᴴ * A‖
  have hM_nonneg : 0 ≤ Mnorm := norm_nonneg (Aᴴ * A)
  set δ : ℝ := gap / (Mnorm + 1)
  have hδ_pos : 0 < δ := div_pos hgap_pos (by linarith)
  have hcoeff_pos : 0 < gap - δ * Mnorm := by
    dsimp only [δ]
    have hdenom : 0 < Mnorm + 1 := by linarith
    have hrew : gap - gap / (Mnorm + 1) * Mnorm = gap / (Mnorm + 1) := by
      field_simp [hdenom.ne']
      ring
    rw [hrew]
    exact hδ_pos
  refine ⟨δ, hδ_pos, fun h hh_ne hh_norm ↦ ?_⟩
  set u : J → 𝕜 := onSupportPart Ne h
  set v : J → 𝕜 := offSupportPart Ne h
  have huv : u + v = h := onSupportPart_add_offSupportPart Ne h
  have hu_supp : ∀ j ∉ Ne, u j = 0 := onSupportPart_eq_zero_of_notMem Ne h
  have hv_supp : ∀ j ∈ Ne, v j = 0 := offSupportPart_eq_zero_of_mem Ne h
  have hu_norm : ‖u‖ ≤ δ := (norm_onSupportPart_le Ne h).trans hh_norm
  obtain ⟨hbound1, hbound2⟩ :=
    modBpdnObj_perturbation_sub_ge hT hmin hu_supp hv_supp hu_norm
  rw [huv] at hbound1 hbound2
  by_cases hv0 : v = 0
  · have hmin' := (isModBpdnSupportMin_def A T Ne γ y bTilde).mp hmin
    have hu_ne : u ≠ 0 := fun hu0 ↦ hh_ne (by rw [← huv, hu0, hv0, add_zero])
    have hbu_ne : bTilde + u ≠ bTilde := fun heq ↦ hu_ne (add_eq_left.mp heq)
    have hbu_supp : ∀ j ∉ Ne, (bTilde + u) j = 0 :=
      fun j hj ↦ by simp [hmin'.1 j hj, hu_supp j hj]
    have hstrict : modBpdnObj A T γ y bTilde < modBpdnObj A T γ y (bTilde + u) := by
      refine lt_of_le_of_ne (hmin'.2 (bTilde + u) hbu_supp) fun heq ↦ hbu_ne ?_
      have hmin_bu : IsModBpdnSupportMin A T Ne γ y (bTilde + u) :=
        (isModBpdnSupportMin_def A T Ne γ y (bTilde + u)).mpr
          ⟨hbu_supp, fun b hb ↦ heq ▸ hmin'.2 b hb⟩
      exact isModBpdnSupportMin_unique hfull hγ hmin_bu hmin
    have hvl1_zero : ‖WithLp.toLp 1 v‖ = 0 := by rw [hv0]; exact norm_zero
    rw [hvl1_zero, mul_zero, add_zero] at hbound1
    exact (sub_pos.mpr hstrict).trans_le hbound1
  · have hv_l1_pos : 0 < ‖WithLp.toLp 1 v‖ :=
      norm_pos_iff.mpr fun h0 ↦ hv0 ((WithLp.toLp_eq_zero 1).mp h0)
    exact (mul_pos hcoeff_pos hv_l1_pos).trans_le hbound2

private lemma modBpdnObj_convex_line [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) {γ : ℝ} (hγ : 0 ≤ γ) (y : I → 𝕜)
    (b h : J → 𝕜) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    modBpdnObj A T γ y (b + (t : 𝕜) • h) - modBpdnObj A T γ y b ≤
      t * (modBpdnObj A T γ y (b + h) - modBpdnObj A T γ y b) := by
  set r₀ : I → 𝕜 := y - A *ᵥ b
  set d : I → 𝕜 := A *ᵥ h
  have hres_t : y - A *ᵥ (b + (t : 𝕜) • h) = r₀ - (t : 𝕜) • d := by
    dsimp only [r₀, d]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    abel
  have hres_1 : y - A *ᵥ (b + h) = r₀ - d := by
    dsimp only [r₀, d]
    rw [Matrix.mulVec_add]
    abel
  have hquad :
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (r₀ - (t : 𝕜) • d)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 r₀‖ ^ 2 ≤
        t * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (r₀ - d)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 r₀‖ ^ 2) := by
    rw [norm_toLp2_sub_sq r₀ ((t : 𝕜) • d), norm_toLp2_sub_sq r₀ d, dotProduct_smul, smul_eq_mul]
    have hre_mul : RCLike.re ((t : 𝕜) * dotProduct (star r₀) d) =
        t * RCLike.re (dotProduct (star r₀) d) := by
      simp [RCLike.mul_re]
    have hsmul_sq : ‖WithLp.toLp 2 ((t : 𝕜) • d)‖ ^ 2 = t ^ 2 * ‖WithLp.toLp 2 d‖ ^ 2 := by
      have h1 : ‖WithLp.toLp 2 ((t : 𝕜) • d)‖ = |t| * ‖WithLp.toLp 2 d‖ := by
        change ‖(t : 𝕜) • WithLp.toLp 2 d‖ = _
        rw [norm_smul, RCLike.norm_ofReal]
      rw [h1, mul_pow, sq_abs]
    rw [hre_mul, hsmul_sq]
    have hd_nonneg : 0 ≤ ‖WithLp.toLp 2 d‖ ^ 2 := sq_nonneg _
    have ht_factor : t ^ 2 ≤ t := by nlinarith
    nlinarith
  have hl1 :
      vecL1NormCompl T (b + (t : 𝕜) • h) ≤
        (1 - t) * vecL1NormCompl T b + t * vecL1NormCompl T (b + h) := by
    have hcomb : b + (t : 𝕜) • h = ((1 - t : ℝ) : 𝕜) • b + (t : 𝕜) • (b + h) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_sub, RCLike.ofReal_one]
      ring
    rw [hcomb]
    refine (vecL1NormCompl_add_le T _ _).trans ?_
    rw [vecL1NormCompl_smul, vecL1NormCompl_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
  have hγ_l1 :
      γ * (vecL1NormCompl T (b + (t : 𝕜) • h) - vecL1NormCompl T b) ≤
        t * (γ * (vecL1NormCompl T (b + h) - vecL1NormCompl T b)) := by
    have hsub :
        vecL1NormCompl T (b + (t : 𝕜) • h) - vecL1NormCompl T b ≤
          t * (vecL1NormCompl T (b + h) - vecL1NormCompl T b) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hγ
    linarith
  rw [modBpdnObj_def A T γ y (b + (t : 𝕜) • h), modBpdnObj_def A T γ y (b + h),
    modBpdnObj_def A T γ y b, hres_t, hres_1]
  linarith

/-- Convexity local-to-global principle (Appendix B, lines 262–263): if $\gamma \ge 0$ and
$L(\tilde{b} + h) - L(\tilde{b}) > 0$ for every nonzero $h$ in an $\ell_\infty$-ball of radius
$\delta > 0$, then $\tilde{b}$ is the unique global minimizer of $L(b)$. -/
theorem isUniqueModBpdnGlobalMin_of_local_strict_min [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T : Finset J} {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ)
    {y : I → 𝕜} {bTilde : J → 𝕜}
    (hlocal : ∀ h : J → 𝕜, h ≠ 0 → ‖h‖ ≤ δ →
      0 < modBpdnObj A T γ y (bTilde + h) - modBpdnObj A T γ y bTilde) :
    IsUniqueModBpdnGlobalMin A T γ y bTilde := by
  have hstrict_global : ∀ b : J → 𝕜, b ≠ bTilde →
      modBpdnObj A T γ y bTilde < modBpdnObj A T γ y b := by
    intro b hb
    set h : J → 𝕜 := b - bTilde
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr hb
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
    set t : ℝ := min 1 (δ / ‖h‖)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ hh_pos)
    have ht_le_one : t ≤ 1 := min_le_left 1 _
    have hth_ne : (t : 𝕜) • h ≠ 0 :=
      smul_ne_zero (RCLike.ofReal_ne_zero.mpr ht_pos.ne') hh_ne
    have hth_norm : ‖(t : 𝕜) • h‖ ≤ δ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos]
      calc t * ‖h‖
        _ ≤ (δ / ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (min_le_right 1 _) hh_pos.le
        _ = δ := div_mul_cancel₀ δ hh_pos.ne'
    have hloc := hlocal ((t : 𝕜) • h) hth_ne hth_norm
    have hconv := modBpdnObj_convex_line A T hγ y bTilde h ht_pos.le ht_le_one
    have hbh : bTilde + h = b := add_sub_cancel bTilde b
    rw [hbh] at hconv
    have hpos_prod : 0 < t * (modBpdnObj A T γ y b - modBpdnObj A T γ y bTilde) :=
      hloc.trans_le hconv
    exact sub_pos.mp (pos_of_mul_pos_right hpos_prod ht_pos.le)
  rw [isUniqueModBpdnGlobalMin_def]
  refine ⟨?_, fun b hbmin ↦ ?_⟩
  · rw [isModBpdnGlobalMin_def]
    intro b
    by_cases hb : b = bTilde
    · subst hb; exact le_rfl
    · exact (hstrict_global b hb).le
  · by_contra hb
    rw [isModBpdnGlobalMin_def] at hbmin
    exact (hstrict_global b hb).not_ge (hbmin bTilde)

/-- Direct off-support residual condition for global uniqueness (Appendix B, equation (24)):
if $T \subseteq N_e$, $A_{N_e}$ has full column rank, $\tilde{b}$ minimizes $L(b)$ on $N_e$, and
$\max_{\omega \notin N_e} |\langle A_\omega, y - A\tilde{b}\rangle| < \gamma$, then $\tilde{b}$
is the unique global minimizer of $L(b)$. -/
theorem isUniqueModBpdnGlobalMin_of_direct_cond [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Ne : Finset J} (hT : T ⊆ Ne) (hfull : HasFullColRank A Ne)
    {γ : ℝ} {y : I → 𝕜} {bTilde : J → 𝕜} (hmin : IsModBpdnSupportMin A T Ne γ y bTilde)
    (hdirect : maxOffSupportCorr A Ne (y - A *ᵥ bTilde) < γ) :
    IsUniqueModBpdnGlobalMin A T γ y bTilde := by
  have hγ : 0 ≤ γ := (maxOffSupportCorr_nonneg A Ne (y - A *ᵥ bTilde)).trans hdirect.le
  obtain ⟨δ, hδ_pos, hlocal⟩ :=
    exists_delta_pos_modBpdnObj_add_gt_of_direct_cond hT hfull hmin hdirect
  exact isUniqueModBpdnGlobalMin_of_local_strict_min hγ hδ_pos hlocal

end PerturbationExpansion

/-! ### 2. Off-Support ERC Quantity, Lemma 2, and Theorem 1 -/

section GlobalRecoveryAndTheorem1

variable {𝕜 I J : Type*} [RCLike 𝕜]

/-- Off-support Exact Recovery Condition vector
$(A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega \in \mathbb{k}^\Delta$ associated with a
column index $\omega \in J$. -/
noncomputable def offSupportERCVec [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) (ω : J) : Δ → 𝕜 :=
  ((schurComplMatrix A T Δ)⁻¹ * ((colSubmatrix A Δ)ᴴ * projComplMatrix A T)) *ᵥ colVec A ω

/-- Definitional unfolding of `offSupportERCVec`. -/
lemma offSupportERCVec_def [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) (ω : J) :
    offSupportERCVec A T Δ ω =
      ((schurComplMatrix A T Δ)⁻¹ * ((colSubmatrix A Δ)ᴴ * projComplMatrix A T)) *ᵥ
        colVec A ω := by
  unfold offSupportERCVec; rfl

/-- Maximum off-support Exact Recovery Condition quantity
$\max_{\omega \notin T \cup \Delta} \|(A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega\|_1$
appearing in Lemma 2 and Theorem 1 (equal to $0$ when $(T \cup \Delta)^c = \emptyset$). -/
noncomputable def maxOffSupportERC [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) : ℝ :=
  (((T ∪ Δ)ᶜ.sup
    (fun ω : J ↦ ‖WithLp.toLp 1 (offSupportERCVec A T Δ ω)‖₊) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `maxOffSupportERC`. -/
lemma maxOffSupportERC_def [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) :
    maxOffSupportERC A T Δ =
      (((T ∪ Δ)ᶜ.sup
        (fun ω : J ↦ ‖WithLp.toLp 1 (offSupportERCVec A T Δ ω)‖₊) : ℝ≥0) : ℝ) := by
  unfold maxOffSupportERC; rfl

lemma maxOffSupportERC_nonneg [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) :
    0 ≤ maxOffSupportERC A T Δ := by
  rw [maxOffSupportERC_def]; exact NNReal.coe_nonneg _

/-- For every $\omega \notin T \cup \Delta$,
$\|(A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega\|_1 \le
\mathrm{maxOffSupportERC}\,A\,T\,\Delta$. -/
theorem norm_toLp1_offSupportERCVec_le_maxOffSupportERC [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I J 𝕜) (T Δ : Finset J) {ω : J}
    (hω : ω ∉ T ∪ Δ) :
    ‖WithLp.toLp 1 (offSupportERCVec A T Δ ω)‖ ≤ maxOffSupportERC A T Δ := by
  rw [← coe_nnNorm, maxOffSupportERC_def, NNReal.coe_le_coe]
  exact Finset.le_sup
    (f := fun k : J ↦ ‖WithLp.toLp 1 (offSupportERCVec A T Δ k)‖₊)
    (Finset.mem_compl.mpr hω)

/-- Upper-bound characterization of `maxOffSupportERC`: for $C \ge 0$,
$\max_{\omega \notin T \cup \Delta} \|(A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega\|_1 \le C$
if and only if $\|(A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega\|_1 \le C$ for every
$\omega \notin T \cup \Delta$. -/
theorem maxOffSupportERC_le_iff [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} {C : ℝ} (hC : 0 ≤ C) :
    maxOffSupportERC A T Δ ≤ C ↔
      ∀ ω ∉ T ∪ Δ, ‖WithLp.toLp 1 (offSupportERCVec A T Δ ω)‖ ≤ C := by
  refine ⟨fun h ω hω ↦ (norm_toLp1_offSupportERCVec_le_maxOffSupportERC A T Δ hω).trans h,
    fun h ↦ ?_⟩
  rw [maxOffSupportERC_def, ← Real.coe_toNNReal C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro ω hω
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C hC]
  exact h ω (Finset.mem_compl.mp hω)

/-- Exact residual inner-product decomposition (Appendix B, lines 314–316):
given a subgradient $g \in \partial(\|\tilde{b}_{T^c}\|_1)$ satisfying
$A_{N_e}(c_{N_e} - \tilde{b}_{N_e}) = \gamma M A_\Delta (A_\Delta^H M A_\Delta)^{-1} g_\Delta$,
for every $\omega \in J$,
$\langle A_\omega, y - A\tilde{b}\rangle = \langle A_\omega, y - A_{N_e} c_{N_e}\rangle +
\gamma \langle (A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega, g_\Delta\rangle$. -/
theorem dotProduct_star_sub_mulVec_colVec_eq [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {T Δ : Finset J} {γ : ℝ}
    {y : I → 𝕜} {bTilde g : J → 𝕜}
    (hb : ∀ j ∉ T ∪ Δ, bTilde j = 0)
    (hres : colSubmatrix A (T ∪ Δ) *ᵥ (genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde) =
      (γ : 𝕜) • ((projComplMatrix A T * colSubmatrix A Δ * (schurComplMatrix A T Δ)⁻¹) *ᵥ
        vecSub Δ g))
    (ω : J) :
    dotProduct (star (colVec A ω)) (y - A *ᵥ bTilde) =
      dotProduct (star (colVec A ω)) (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y) +
        (γ : 𝕜) * dotProduct (star (offSupportERCVec A T Δ ω)) (vecSub Δ g) := by
  have hsplit : y - A *ᵥ bTilde =
      (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y) +
        colSubmatrix A (T ∪ Δ) *ᵥ (genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde) := by
    rw [mulVec_eq_colSubmatrix_mulVec A hb, Matrix.mulVec_sub]
    abel
  have hinner :
      dotProduct (star (colVec A ω))
        (((projComplMatrix A T * colSubmatrix A Δ * (schurComplMatrix A T Δ)⁻¹) *ᵥ
          vecSub Δ g)) =
      dotProduct (star (offSupportERCVec A T Δ ω)) (vecSub Δ g) := by
    rw [dotProduct_star_mulVec, offSupportERCVec_def]
    congr 2
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_schurComplMatrix_inv,
      projComplMatrix_conjTranspose]
  rw [hsplit, dotProduct_add, hres, dotProduct_smul, smul_eq_mul, hinner]

/-- Residual inner-product triangle inequality (Appendix B, equation (25)):
$|\langle A_\omega, y - A\tilde{b}\rangle| \le |\langle A_\omega, y - A_{N_e} c_{N_e}\rangle| +
\gamma |\langle (A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega, g_\Delta\rangle|$. -/
theorem norm_dotProduct_star_sub_mulVec_colVec_le [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {T Δ : Finset J} {γ : ℝ} (hγ : 0 ≤ γ)
    {y : I → 𝕜} {bTilde g : J → 𝕜} (hb : ∀ j ∉ T ∪ Δ, bTilde j = 0)
    (hres : colSubmatrix A (T ∪ Δ) *ᵥ (genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde) =
      (γ : 𝕜) • ((projComplMatrix A T * colSubmatrix A Δ * (schurComplMatrix A T Δ)⁻¹) *ᵥ
        vecSub Δ g))
    (ω : J) :
    ‖dotProduct (star (colVec A ω)) (y - A *ᵥ bTilde)‖ ≤
      ‖dotProduct (star (colVec A ω)) (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ +
        γ * ‖dotProduct (star (offSupportERCVec A T Δ ω)) (vecSub Δ g)‖ := by
  rw [dotProduct_star_sub_mulVec_colVec_eq hb hres ω]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hγ]

/-- Tight subgradient-dependent sufficient condition for global uniqueness (Appendix B,
equation (26)): if $A_{T \cup \Delta}$ has full column rank, $\tilde{b}$ minimizes $L(b)$ on
$T \cup \Delta$ with $g \in \partial(\|\tilde{b}_{T^c}\|_1)$ satisfying
$A_{N_e}(c_{N_e} - \tilde{b}_{N_e}) = \gamma M A_\Delta (A_\Delta^H M A_\Delta)^{-1} g_\Delta$,
and for every $\omega \notin T \cup \Delta$,
$|\langle A_\omega, y - A_{N_e} c_{N_e}\rangle| +
\gamma |\langle (A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega, g_\Delta\rangle| < \gamma$,
then $\tilde{b}$ is the unique global minimizer of $L(b)$. -/
theorem isUniqueModBpdnGlobalMin_of_tight_cond [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {T Δ : Finset J}
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 < γ) {y : I → 𝕜} {bTilde g : J → 𝕜}
    (hmin : IsModBpdnSupportMin A T (T ∪ Δ) γ y bTilde)
    (hres : colSubmatrix A (T ∪ Δ) *ᵥ (genieLSOn A (T ∪ Δ) y - vecSub (T ∪ Δ) bTilde) =
      (γ : 𝕜) • ((projComplMatrix A T * colSubmatrix A Δ * (schurComplMatrix A T Δ)⁻¹) *ᵥ
        vecSub Δ g))
    (htight : ∀ ω ∉ T ∪ Δ,
      ‖dotProduct (star (colVec A ω)) (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ +
        γ * ‖dotProduct (star (offSupportERCVec A T Δ ω)) (vecSub Δ g)‖ < γ) :
    IsUniqueModBpdnGlobalMin A T γ y bTilde := by
  refine isUniqueModBpdnGlobalMin_of_direct_cond Finset.subset_union_left hfull hmin ?_
  rw [maxOffSupportCorr_lt_iff hγ]
  intro ω hω
  have hsupp : ∀ j ∉ T ∪ Δ, bTilde j = 0 :=
    ((isModBpdnSupportMin_def A T (T ∪ Δ) γ y bTilde).mp hmin).1
  exact (norm_dotProduct_star_sub_mulVec_colVec_le hγ.le hsupp hres ω).trans_lt (htight ω hω)

/-- Because $y - A_{N_e} c_{N_e}$ is orthogonal to $A_\omega$ for every $\omega \in N_e$
(Appendix B, lines 328–330), the off-support correlation maximum
$\max_{\omega \notin N_e} |\langle A_\omega, y - A_{N_e} c_{N_e}\rangle|$ equals the full
$\ell_\infty$ norm $\|A^H (y - A_{N_e} c_{N_e})\|_\infty$. -/
theorem maxOffSupportCorr_sub_genieLS_eq_norm [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {Ne : Finset J} (hfull : HasFullColRank A Ne) (y : I → 𝕜) :
    maxOffSupportCorr A Ne (y - colSubmatrix A Ne *ᵥ genieLSOn A Ne y) =
      ‖Aᴴ *ᵥ (y - colSubmatrix A Ne *ᵥ genieLSOn A Ne y)‖ := by
  set r : I → 𝕜 := y - colSubmatrix A Ne *ᵥ genieLSOn A Ne y
  refine le_antisymm
    ((maxOffSupportCorr_le_iff (norm_nonneg (Aᴴ *ᵥ r))).mpr fun ω _ ↦ by
      rw [← conjTranspose_mulVec_apply]
      exact norm_le_pi_norm (Aᴴ *ᵥ r) ω)
    ((pi_norm_le_iff_of_nonneg (maxOffSupportCorr_nonneg A Ne r)).mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ Ne
  · rw [conjTranspose_mulVec_sub_genieLS_apply_of_mem hfull y hω, norm_zero]
    exact maxOffSupportCorr_nonneg A Ne r
  · rw [conjTranspose_mulVec_apply]
    exact norm_dotProduct_star_colVec_le_maxOffSupportCorr A Ne r hω

/-- Hölder duality bound on the ERC inner product (Appendix B, lines 330–332): for any
$g \in \partial(\|\tilde{b}_{T^c}\|_1)$ and $\omega \in J$,
$|\langle (A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega, g_\Delta\rangle| \le
\|(A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega\|_1$. -/
theorem norm_dotProduct_star_offSupportERCVec_le [Fintype I] [DecidableEq I]
    [DecidableEq J] {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    {bTilde g : J → 𝕜} (hg : g ∈ subgradL1Compl T bTilde) (ω : J) :
    ‖dotProduct (star (offSupportERCVec A T Δ ω)) (vecSub Δ g)‖ ≤
      ‖WithLp.toLp 1 (offSupportERCVec A T Δ ω)‖ := by
  calc ‖dotProduct (star (offSupportERCVec A T Δ ω)) (vecSub Δ g)‖
    _ ≤ ‖WithLp.toLp 1 (offSupportERCVec A T Δ ω)‖ * ‖vecSub Δ g‖ :=
        norm_dotProduct_star_le_l1_mul_norm _ _
    _ ≤ ‖WithLp.toLp 1 (offSupportERCVec A T Δ ω)‖ * 1 :=
        mul_le_mul_of_nonneg_left
          (norm_vecSub_le_one_of_mem_subgradL1Compl hdisj hg)
          (norm_nonneg _)
    _ = ‖WithLp.toLp 1 (offSupportERCVec A T Δ ω)‖ := mul_one _

/-- **Lemma 2** (Unique global minimizer sufficient condition, Section II-B lines 97–104 and
Appendix B equation (27)): if $T$ and $\Delta$ are disjoint, $A_{N_e}$ ($N_e = T \cup \Delta$) has
full column rank, $\gamma \ge 0$, $\tilde{b}$ minimizes $L(b)$ over vectors supported on $N_e$, and
$\|A^H (y - A_{N_e} c_{N_e})\|_\infty < \gamma \big(1 - \max_{\omega \notin N_e}
\|(A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega\|_1\big)$, then $\tilde{b}$ is the unique
global minimizer of the Modified-BPDN objective $L(b)$. -/
theorem lemma2_unique_global_minimizer [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ) {y : I → 𝕜} {bTilde : J → 𝕜}
    (hmin : IsModBpdnSupportMin A T (T ∪ Δ) γ y bTilde)
    (hcond :
      ‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ <
        γ * (1 - maxOffSupportERC A T Δ)) :
    IsUniqueModBpdnGlobalMin A T γ y bTilde := by
  have hprod_pos : 0 < γ * (1 - maxOffSupportERC A T Δ) :=
    (norm_nonneg _).trans_lt hcond
  have hγ_pos : 0 < γ := by
    rcases eq_or_lt_of_le hγ with rfl | hpos
    · simp at hprod_pos
    · exact hpos
  obtain ⟨g, hg, _, hres⟩ := lemma1_exists_subgrad_and_mulVec_sub_eq hdisj hfull hγ hmin
  refine isUniqueModBpdnGlobalMin_of_tight_cond hfull hγ_pos hmin hres fun ω hω ↦ ?_
  have h1 :
      ‖dotProduct (star (colVec A ω)) (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ ≤
        ‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ := by
    rw [← conjTranspose_mulVec_apply]
    exact norm_le_pi_norm _ ω
  have h2 :
      ‖dotProduct (star (offSupportERCVec A T Δ ω)) (vecSub Δ g)‖ ≤ maxOffSupportERC A T Δ :=
    (norm_dotProduct_star_offSupportERCVec_le hdisj hg ω).trans
      (norm_toLp1_offSupportERCVec_le_maxOffSupportERC A T Δ hω)
  have h3 :
      γ * ‖dotProduct (star (offSupportERCVec A T Δ ω)) (vecSub Δ g)‖ ≤
        γ * maxOffSupportERC A T Δ :=
    mul_le_mul_of_nonneg_left h2 hγ
  linarith

/-- **Lemma 2** stated directly for the canonical support-restricted minimizer
$\tilde{b} = \mathrm{restrictedModBpdnMin}\,A\,T\,(T \cup \Delta)\,\gamma\,y$. -/
theorem lemma2_restrictedModBpdnMin_isUniqueModBpdnGlobalMin [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ) (y : I → 𝕜)
    (hcond :
      ‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ <
        γ * (1 - maxOffSupportERC A T Δ)) :
    IsUniqueModBpdnGlobalMin A T γ y (restrictedModBpdnMin A T (T ∪ Δ) γ y) :=
  lemma2_unique_global_minimizer hdisj hfull hγ
    (restrictedModBpdnMin_isModBpdnSupportMin T y hfull hγ) hcond

/-- **Theorem 1, Part 1** (Existence, uniqueness, and support containment of the global
Modified-BPDN minimizer, Section II-B lines 108–116): if $T$ and $\Delta$ are disjoint, $A_{N_e}$
($N_e = T \cup \Delta$) has full column rank, $\gamma \ge 0$, and condition (7) holds, then the
Modified-BPDN optimization problem has a unique global minimizer $\tilde{b}$ and $\tilde{b}$ is
supported on $N_e = T \cup \Delta$. -/
theorem theorem1_part1_unique_global_minimizer [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ) (y : I → 𝕜)
    (hcond :
      ‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ <
        γ * (1 - maxOffSupportERC A T Δ)) :
    ∃ bTilde : J → 𝕜, IsUniqueModBpdnGlobalMin A T γ y bTilde ∧ ∀ j ∉ T ∪ Δ, bTilde j = 0 := by
  set bTilde := restrictedModBpdnMin A T (T ∪ Δ) γ y
  exact ⟨bTilde, lemma2_restrictedModBpdnMin_isUniqueModBpdnGlobalMin hdisj hfull hγ y hcond,
    restrictedModBpdnMin_eq_zero_of_notMem A T (T ∪ Δ) γ y⟩

/-- **Theorem 1, Part 2 ($\ell_\infty$ bound)** (Section II-B lines 117–121, equation (8)):
under the hypotheses of Theorem 1 with $y = A x + w$ and $\mathrm{supp}(x) \subseteq T \cup \Delta$,
the unique global minimizer $\tilde{b}$ of $L(b)$ satisfies
$\|\tilde{b} - x\|_\infty \le \gamma \max\big(\|(A_T^H A_T)^{-1} A_T^H A_\Delta
(A_\Delta^H M A_\Delta)^{-1}\|_\infty, \|(A_\Delta^H M A_\Delta)^{-1}\|_\infty\big) +
\|(A_{N_e}^H A_{N_e})^{-1} A_{N_e}^H\|_\infty \|w\|_\infty$. -/
theorem theorem1_part2_lInf_bound [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ)
    {x : J → 𝕜} (hx : ∀ j ∉ T ∪ Δ, x j = 0) (w : I → 𝕜)
    (hcond :
      ‖Aᴴ *ᵥ (noisyMeasurement A x w -
        colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) (noisyMeasurement A x w))‖ <
        γ * (1 - maxOffSupportERC A T Δ))
    {bTilde : J → 𝕜} (hmin : IsModBpdnGlobalMin A T γ (noisyMeasurement A x w) bTilde) :
    ‖bTilde - x‖ ≤
      γ * max
        ‖(gramSubmatrix A T)⁻¹ * (colSubmatrix A T)ᴴ * colSubmatrix A Δ *
          (schurComplMatrix A T Δ)⁻¹‖
        ‖(schurComplMatrix A T Δ)⁻¹‖ +
      ‖(gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ‖ * ‖w‖ := by
  set y := noisyMeasurement A x w
  set b0 := restrictedModBpdnMin A T (T ∪ Δ) γ y
  have huniq := lemma2_restrictedModBpdnMin_isUniqueModBpdnGlobalMin hdisj hfull hγ y hcond
  rw [isUniqueModBpdnGlobalMin_def] at huniq
  have hb_eq : bTilde = b0 := huniq.2 bTilde hmin
  have hsupp_min : IsModBpdnSupportMin A T (T ∪ Δ) γ y bTilde :=
    hb_eq ▸ restrictedModBpdnMin_isModBpdnSupportMin T y hfull hγ
  set c := genieLS A (T ∪ Δ) y
  have hsplit : bTilde - x = (bTilde - c) + (c - x) := by abel
  calc ‖bTilde - x‖
    _ = ‖(bTilde - c) + (c - x)‖ := by rw [hsplit]
    _ ≤ ‖bTilde - c‖ + ‖c - x‖ := norm_add_le _ _
    _ ≤ γ * max
          ‖(gramSubmatrix A T)⁻¹ * (colSubmatrix A T)ᴴ * colSubmatrix A Δ *
            (schurComplMatrix A T Δ)⁻¹‖
          ‖(schurComplMatrix A T Δ)⁻¹‖ +
        ‖(gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ‖ * ‖w‖ :=
        add_le_add
          (lemma1_lInf_bound hdisj hfull hγ hsupp_min)
          (norm_genieLS_sub_le hfull hx w)

/-- **Theorem 1, Part 2 (Computable $\ell_2$ bound)** (Section II-B lines 123–124, equation (9)):
under the hypotheses of Theorem 1 with $y = A x + w$ and $\mathrm{supp}(x) \subseteq T \cup \Delta$,
the unique global minimizer $\tilde{b}$ of $L(b)$ satisfies
$\|\tilde{b} - x\|_2 \le \|(A_{N_e}^H A_{N_e})^{-1} A_{N_e}^H\|_2 \|w\|_2 +
\gamma \sqrt{|\Delta|} \sqrt{\|(A_T^H A_T)^{-1} A_T^H A_\Delta (A_\Delta^H M A_\Delta)^{-1}\|_2^2 +
\|(A_\Delta^H M A_\Delta)^{-1}\|_2^2}$. -/
theorem theorem1_part2_l2_computable_bound [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {T Δ : Finset J} (hdisj : Disjoint T Δ)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ)
    {x : J → 𝕜} (hx : ∀ j ∉ T ∪ Δ, x j = 0) (w : I → 𝕜)
    (hcond :
      ‖Aᴴ *ᵥ (noisyMeasurement A x w -
        colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) (noisyMeasurement A x w))‖ <
        γ * (1 - maxOffSupportERC A T Δ))
    {bTilde : J → 𝕜} (hmin : IsModBpdnGlobalMin A T γ (noisyMeasurement A x w) bTilde) :
    ‖WithLp.toLp 2 (bTilde - x)‖ ≤
      Matrix.l2OpNorm ((gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ) *
        ‖WithLp.toLp 2 w‖ +
      γ * Real.sqrt Δ.card *
        Real.sqrt
          (Matrix.l2OpNorm
            ((gramSubmatrix A T)⁻¹ * (colSubmatrix A T)ᴴ * colSubmatrix A Δ *
              (schurComplMatrix A T Δ)⁻¹) ^ 2 +
            Matrix.l2OpNorm (schurComplMatrix A T Δ)⁻¹ ^ 2) := by
  set y := noisyMeasurement A x w
  set b0 := restrictedModBpdnMin A T (T ∪ Δ) γ y
  have huniq := lemma2_restrictedModBpdnMin_isUniqueModBpdnGlobalMin hdisj hfull hγ y hcond
  rw [isUniqueModBpdnGlobalMin_def] at huniq
  have hb_eq : bTilde = b0 := huniq.2 bTilde hmin
  have hsupp_min : IsModBpdnSupportMin A T (T ∪ Δ) γ y bTilde :=
    hb_eq ▸ restrictedModBpdnMin_isModBpdnSupportMin T y hfull hγ
  set c := genieLS A (T ∪ Δ) y
  have hsplit : bTilde - x = (c - x) + (bTilde - c) := by abel
  calc ‖WithLp.toLp 2 (bTilde - x)‖
    _ = ‖WithLp.toLp 2 (c - x) + WithLp.toLp 2 (bTilde - c)‖ := by rw [hsplit]; rfl
    _ ≤ ‖WithLp.toLp 2 (c - x)‖ + ‖WithLp.toLp 2 (bTilde - c)‖ := norm_add_le _ _
    _ ≤ Matrix.l2OpNorm ((gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ) *
          ‖WithLp.toLp 2 w‖ +
        γ * Real.sqrt Δ.card *
          Real.sqrt
            (Matrix.l2OpNorm
              ((gramSubmatrix A T)⁻¹ * (colSubmatrix A T)ᴴ * colSubmatrix A Δ *
                (schurComplMatrix A T Δ)⁻¹) ^ 2 +
              Matrix.l2OpNorm (schurComplMatrix A T Δ)⁻¹ ^ 2) :=
        add_le_add
          (norm_toLp2_genieLS_sub_le hfull hx w)
          (lemma1_l2_computable_bound hdisj hfull hγ hsupp_min)

/-- **Theorem 1, Part 2 (RIP $\ell_2$ bound)** (Section II-B line 125, equation (10)):
under the RIP and restricted-orthogonality hypotheses with $\delta_{|T|} < 1$, $\delta_{|N_e|} < 1$,
and $1 - \delta_{|\Delta|} - \theta_{|T|, |\Delta|}^2 / (1 - \delta_{|T|}) > 0$, if condition (7)
holds for $y = A x + w$ with $\mathrm{supp}(x) \subseteq T \cup \Delta$, then the unique global
minimizer $\tilde{b}$ of $L(b)$ satisfies
$\|\tilde{b} - x\|_2 \le \gamma \sqrt{|\Delta|}
\sqrt{\frac{\theta_{|T|, |\Delta|}^2}{(1 - \delta_{|T|})^2} + 1} \cdot
\frac{1}{1 - \delta_{|\Delta|} - \theta_{|T|, |\Delta|}^2 / (1 - \delta_{|T|})} +
\frac{\|w\|_2}{\sqrt{1 - \delta_{|N_e|}}}$. -/
theorem theorem1_part2_l2_rip_bound [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J} {δT δΔ δNe θ γ : ℝ}
    (hdisj : Disjoint T Δ) (hAT : Matrix.IsRCLikeRestrictedIsometry A T.card δT)
    (hAΔ : Matrix.IsRCLikeRestrictedIsometry A Δ.card δΔ)
    (hANe : Matrix.IsRCLikeRestrictedIsometry A (T ∪ Δ).card δNe)
    (hθ : Matrix.IsRCLikeRestrictedOrthogonal A T.card Δ.card θ) (hδT : δT < 1) (hδNe : δNe < 1)
    (hdenom : 0 < 1 - δΔ - θ ^ 2 / (1 - δT)) (hγ : 0 ≤ γ)
    {x : J → 𝕜} (hx : ∀ j ∉ T ∪ Δ, x j = 0) (w : I → 𝕜)
    (hcond :
      ‖Aᴴ *ᵥ (noisyMeasurement A x w -
        colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) (noisyMeasurement A x w))‖ <
        γ * (1 - maxOffSupportERC A T Δ))
    {bTilde : J → 𝕜} (hmin : IsModBpdnGlobalMin A T γ (noisyMeasurement A x w) bTilde) :
    ‖WithLp.toLp 2 (bTilde - x)‖ ≤
      γ * Real.sqrt Δ.card *
        Real.sqrt (θ ^ 2 / (1 - δT) ^ 2 + 1) * (1 / (1 - δΔ - θ ^ 2 / (1 - δT))) +
      ‖WithLp.toLp 2 w‖ / Real.sqrt (1 - δNe) := by
  have hfull : HasFullColRank A (T ∪ Δ) := hasFullColRank_of_rip hANe hδNe
  have hcomp := theorem1_part2_l2_computable_bound hdisj hfull hγ hx w hcond hmin
  have hnoise :
      Matrix.l2OpNorm ((gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ) *
        ‖WithLp.toLp 2 w‖ ≤
      ‖WithLp.toLp 2 w‖ / Real.sqrt (1 - δNe) := by
    calc Matrix.l2OpNorm ((gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ) *
          ‖WithLp.toLp 2 w‖
      _ ≤ (1 / Real.sqrt (1 - δNe)) * ‖WithLp.toLp 2 w‖ :=
          mul_le_mul_of_nonneg_right
            (l2OpNorm_gramSubmatrix_inv_mul_conjTranspose_le hANe hδNe)
            (norm_nonneg _)
      _ = ‖WithLp.toLp 2 w‖ / Real.sqrt (1 - δNe) := one_div_mul_eq_div _ _
  have hmat :
      γ * Real.sqrt Δ.card *
        Real.sqrt
          (Matrix.l2OpNorm
            ((gramSubmatrix A T)⁻¹ * (colSubmatrix A T)ᴴ * colSubmatrix A Δ *
              (schurComplMatrix A T Δ)⁻¹) ^ 2 +
            Matrix.l2OpNorm (schurComplMatrix A T Δ)⁻¹ ^ 2) ≤
      γ * Real.sqrt Δ.card *
        Real.sqrt (θ ^ 2 / (1 - δT) ^ 2 + 1) * (1 / (1 - δΔ - θ ^ 2 / (1 - δT))) := by
    rw [mul_assoc (γ * Real.sqrt Δ.card)]
    have hfac := modBpdnL2MatrixFactor_le_rip hdisj hAT hAΔ hθ hδT hdenom
    rw [modBpdnL2MatrixFactor_def, blockInvTop_def, blockInvBot_def] at hfac
    exact mul_le_mul_of_nonneg_left hfac (mul_nonneg hγ (Real.sqrt_nonneg _))
  linarith

/-- **Theorem 1 (Combined Modified-BPDN Recovery Theorem)** (Section II-B lines 108–128):
for any valid partially known support split $(T, \Delta, \Delta_e)$ (`IsValidSupportSplit T Δ Δe`)
and signal $x$ supported on the true support $N = \mathrm{trueSupport}\,T\,\Delta\,\Delta_e$, if
$A_{N_e}$ ($N_e = \mathrm{extendedSupport}\,T\,\Delta = T \cup \Delta$) has full column rank,
$\gamma \ge 0$, and condition (7) holds for $y = A x + w$, then $\tilde{b} =
\mathrm{restrictedModBpdnMin}\,A\,T\,(T \cup \Delta)\,\gamma\,y$ is the unique global minimizer of
$L(b)$, is supported on $N_e$, and satisfies both the computable $\ell_\infty$ bound (8) and the
computable $\ell_2$ bound (9). -/
theorem theorem1_modBpdn_recovery [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ Δe : Finset J} (hsplit : IsValidSupportSplit T Δ Δe)
    (hfull : HasFullColRank A (T ∪ Δ)) {γ : ℝ} (hγ : 0 ≤ γ)
    {x : J → 𝕜} (hx : ∀ j ∉ trueSupport T Δ Δe, x j = 0) (w : I → 𝕜)
    (hcond :
      ‖Aᴴ *ᵥ (noisyMeasurement A x w -
        colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) (noisyMeasurement A x w))‖ <
        γ * (1 - maxOffSupportERC A T Δ)) :
    let y := noisyMeasurement A x w
    let bTilde := restrictedModBpdnMin A T (T ∪ Δ) γ y
    IsUniqueModBpdnGlobalMin A T γ y bTilde ∧
      (∀ j ∉ T ∪ Δ, bTilde j = 0) ∧
      ‖bTilde - x‖ ≤
        γ * modBpdnLInfFactor A T Δ +
          ‖(gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ‖ * ‖w‖ ∧
      ‖WithLp.toLp 2 (bTilde - x)‖ ≤
        Matrix.l2OpNorm ((gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ) *
          ‖WithLp.toLp 2 w‖ +
        γ * Real.sqrt Δ.card * modBpdnL2MatrixFactor A T Δ := by
  have hdisj : Disjoint T Δ := (isValidSupportSplit_iff.mp hsplit).1
  have hx_ext : ∀ j ∉ T ∪ Δ, x j = 0 := fun j hj ↦
    hx j fun hjN ↦ hj (extendedSupport_def T Δ ▸ trueSupport_subset_extendedSupport T Δ Δe hjN)
  set y := noisyMeasurement A x w
  set bTilde := restrictedModBpdnMin A T (T ∪ Δ) γ y
  have huniq : IsUniqueModBpdnGlobalMin A T γ y bTilde :=
    lemma2_restrictedModBpdnMin_isUniqueModBpdnGlobalMin hdisj hfull hγ y hcond
  have hglob : IsModBpdnGlobalMin A T γ y bTilde :=
    (isUniqueModBpdnGlobalMin_def A T γ y bTilde ▸ huniq).1
  refine ⟨huniq, restrictedModBpdnMin_eq_zero_of_notMem A T (T ∪ Δ) γ y, ?_, ?_⟩
  · rw [modBpdnLInfFactor_def, blockInvTop_def, blockInvBot_def]
    exact theorem1_part2_lInf_bound hdisj hfull hγ hx_ext w hcond hglob
  · rw [modBpdnL2MatrixFactor_def, blockInvTop_def, blockInvBot_def]
    exact theorem1_part2_l2_computable_bound hdisj hfull hγ hx_ext w hcond hglob

end GlobalRecoveryAndTheorem1

end Papers.arxiv_0910_1623
