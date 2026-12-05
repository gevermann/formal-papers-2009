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

public import Papers.arxiv_0910_1623.GlobalRecovery

/-!
# Standard BPDN Specialization, Known-Support Limit, Critical $\gamma^*$, and Non-Vacuity Witnesses

This module formalizes the specialization of Modified-BPDN to standard Basis Pursuit Denoising
(BPDN) when the known support is empty ($T = \emptyset$, $\Delta = N$, $\Delta_e = \emptyset$),
the opposite limit of completely known support ($\Delta = \emptyset$, where the unique
Modified-BPDN minimizer coincides with the genie-aided least-squares estimate $c$), the critical
regularization threshold $\gamma^*$ from Section III, the Section II-B worked RIP numerical
comparison and its noise-factor formalization note ($1/\sqrt{1 - 0.5} = \sqrt{2} \approx 1.414$
rather than $0.7$), and concrete underdetermined real and complex compressive sensing witnesses
jointly inhabiting Theorem 1 (including RIP and restricted-orthogonality hypotheses) over
arbitrary `[RCLike 𝕜]` ($\mathbb{R}$ or $\mathbb{C}$).

## Main declarations

- **Standard BPDN ($T = \emptyset$, $\Delta = N$)**: `modBpdnObj_empty_known`,
  `offSupportERCVec_empty_known`, `bpdnMaxOffSupportERC`, `maxOffSupportERC_empty_known`,
  `modBpdnLInfFactor_empty_known`, `modBpdnL2MatrixFactor_empty_known`,
  `bpdn_unique_global_minimizer`, `bpdn_lInf_bound`, `bpdn_l2_computable_bound`,
  `bpdn_l2_rip_bound`.
- **Known support ($\Delta = \emptyset$), critical $\gamma^*$, and Section II-B comparison**:
  `modBpdnLInfFactor_empty_unknown`, `modBpdnL2MatrixFactor_empty_unknown`,
  `maxOffSupportERC_empty_unknown`, `eq_genieLS_of_isModBpdnSupportMin_empty_unknown`,
  `restrictedModBpdnMin_empty_unknown_eq_genieLS`, `criticalGamma`,
  `erc_cond_iff_criticalGamma_lt`, `section2b_noise_factor_erratum`,
  `section2b_numerical_comparison`.
- **Non-vacuity witnesses (real and complex / RIP+ROC)**: `witnessMatrix`,
  `theorem1_intended_domain_nonvacuous`, `ripWitnessMatrix`,
  `theorem1_rip_intended_domain_nonvacuous`.

## Source correspondence

Corresponds to `ModifiedBPDN.tex`: Section II-B (lines 129–141,
equations (11)–(13) and worked numerical comparison) and Section III (lines 145–146, 163–170, 196:
unnumbered critical $\gamma^*$ at lines 164–167 and $|\Delta| = 0$ genie-aided least-squares
coincidence).

## Formalization notes

- Section II-B (line 141 of `ModifiedBPDN.tex`): for $\delta_{|N|} = 0.5$, the text writes
  $0.7 \|w\|_2$ for the noise term $\|w\|_2 / \sqrt{1 - \delta_{|N|}}$ (computing $\sqrt{0.5}
  \approx 0.707$ instead of $1 / \sqrt{0.5} = \sqrt{2} \approx 1.414$) and drops the square root
  in $1.3 \gamma_{\mathrm{modBPDN}} |\Delta|$. `section2b_noise_factor_erratum` establishes the
  exact value $\sqrt{2} > 1.41 > 0.7$, and `section2b_numerical_comparison` proves the sharp
  repaired comparison using $\sqrt{|\Delta|}$. See `Papers/arxiv_0910_1623/README.md`
  (`## Formalization Notes`).
-/

public section

open scoped Matrix Matrix.Norms.Operator NNReal ENNReal

namespace Papers.arxiv_0910_1623

/-! ### 1. Standard BPDN Specialization ($T = \emptyset$, $\Delta = N$, $\Delta_e = \emptyset$) -/

section StandardBPDN

variable {𝕜 I J K : Type*} [RCLike 𝕜]

/-- When the known support $T = \emptyset$, the Modified-BPDN objective reduces to the standard
Basis Pursuit Denoising (BPDN) objective $\frac{1}{2}\|y - A b\|_2^2 + \gamma \|b\|_1$. -/
theorem modBpdnObj_empty_known [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (γ : ℝ) (y : I → 𝕜) (b : J → 𝕜) :
    modBpdnObj A ∅ γ y b =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - A *ᵥ b)‖ ^ 2 + γ * ‖WithLp.toLp 1 b‖ := by
  rw [modBpdnObj_def, vecL1NormCompl_empty]

/-- When $T = \emptyset$ and $\Delta = N$, the off-support ERC vector
$(A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega$ simplifies to
$(A_N^H A_N)^{-1} A_N^H A_\omega$. -/
theorem offSupportERCVec_empty_known [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (N : Finset J) (ω : J) :
    offSupportERCVec A ∅ N ω =
      ((gramSubmatrix A N)⁻¹ * (colSubmatrix A N)ᴴ) *ᵥ colVec A ω := by
  rw [offSupportERCVec_def, schurComplMatrix_empty_known, projComplMatrix_empty, Matrix.mul_one]

/-- Maximum off-support BPDN Exact Recovery Condition quantity
$\max_{\omega \notin N} \|(A_N^H A_N)^{-1} A_N^H A_\omega\|_1$. -/
noncomputable def bpdnMaxOffSupportERC [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (N : Finset J) : ℝ :=
  ((Nᶜ.sup
    (fun ω : J ↦
      ‖WithLp.toLp 1 (((gramSubmatrix A N)⁻¹ * (colSubmatrix A N)ᴴ) *ᵥ colVec A ω)‖₊) :
      ℝ≥0) : ℝ)

/-- Definitional unfolding of `bpdnMaxOffSupportERC`. -/
lemma bpdnMaxOffSupportERC_def [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (N : Finset J) :
    bpdnMaxOffSupportERC A N =
      ((Nᶜ.sup
        (fun ω : J ↦
          ‖WithLp.toLp 1 (((gramSubmatrix A N)⁻¹ * (colSubmatrix A N)ᴴ) *ᵥ colVec A ω)‖₊) :
          ℝ≥0) : ℝ) := by
  unfold bpdnMaxOffSupportERC; rfl

/-- When $T = \emptyset$ and $\Delta = N$, `maxOffSupportERC A ∅ N` reduces to Tropp's BPDN Exact
Recovery Condition quantity `bpdnMaxOffSupportERC A N`. -/
theorem maxOffSupportERC_empty_known [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (N : Finset J) :
    maxOffSupportERC A ∅ N = bpdnMaxOffSupportERC A N := by
  rw [maxOffSupportERC_def, bpdnMaxOffSupportERC_def, Finset.empty_union]
  simp only [offSupportERCVec_empty_known]

private lemma linftyOpNorm_empty_left [Fintype J] (M : Matrix (∅ : Finset K) J 𝕜) :
    ‖M‖ = 0 := by
  have h0 : M = 0 := by ext ⟨i, hi⟩; exact (Finset.notMem_empty i hi).elim
  rw [h0, norm_zero]

private lemma l2OpNorm_empty_left [Fintype J] [DecidableEq J] (M : Matrix (∅ : Finset K) J 𝕜) :
    Matrix.l2OpNorm M = 0 := by
  have h0 : M = 0 := by ext ⟨i, hi⟩; exact (Finset.notMem_empty i hi).elim
  rw [h0, Matrix.l2OpNorm_zero]

/-- When $T = \emptyset$ and $\Delta = N$, `modBpdnLInfFactor A ∅ N` simplifies to
$\|(A_N^H A_N)^{-1}\|_\infty$. -/
theorem modBpdnLInfFactor_empty_known [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (N : Finset J) :
    modBpdnLInfFactor A ∅ N = ‖(gramSubmatrix A N)⁻¹‖ := by
  rw [modBpdnLInfFactor_def, blockInvTop_def, blockInvBot_def, linftyOpNorm_empty_left,
    schurComplMatrix_empty_known, max_eq_right (norm_nonneg _)]

/-- When $T = \emptyset$ and $\Delta = N$, `modBpdnL2MatrixFactor A ∅ N` simplifies to
$\|(A_N^H A_N)^{-1}\|_2$. -/
theorem modBpdnL2MatrixFactor_empty_known [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (N : Finset J) :
    modBpdnL2MatrixFactor A ∅ N = Matrix.l2OpNorm (gramSubmatrix A N)⁻¹ := by
  rw [modBpdnL2MatrixFactor_def, blockInvTop_def, blockInvBot_def, l2OpNorm_empty_left,
    schurComplMatrix_empty_known, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (Matrix.l2OpNorm_nonneg _)]

/-- **BPDN Exact Recovery Condition for Unique Global Minimizer** (Section II-B lines 129–133,
equation (11)): setting $T = \emptyset$ and $\Delta = N$, if $A_N$ has full column rank,
$\gamma \ge 0$, and
$\|A^H (y - A_N (A_N^H A_N)^{-1} A_N^H y)\|_\infty < \gamma \big(1 - \max_{\omega \notin N}
\|(A_N^H A_N)^{-1} A_N^H A_\omega\|_1\big)$, then
$\tilde{b}_{\mathrm{BPDN}} = \mathrm{restrictedModBpdnMin}\,A\,\emptyset\,N\,\gamma\,y$ is the
unique global minimizer of $\frac{1}{2}\|y - A b\|_2^2 + \gamma \|b\|_1$ and is supported on $N$.
-/
theorem bpdn_unique_global_minimizer [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {N : Finset J} (hfull : HasFullColRank A N) {γ : ℝ} (hγ : 0 ≤ γ)
    (y : I → 𝕜)
    (herc :
      ‖Aᴴ *ᵥ (y - colSubmatrix A N *ᵥ genieLSOn A N y)‖ <
        γ * (1 - bpdnMaxOffSupportERC A N)) :
    IsUniqueModBpdnGlobalMin A ∅ γ y (restrictedModBpdnMin A ∅ N γ y) ∧
      ∀ j ∉ N, restrictedModBpdnMin A ∅ N γ y j = 0 := by
  classical
  have hfull_union : HasFullColRank A (∅ ∪ N) := by rwa [Finset.empty_union]
  have hcond : ‖Aᴴ *ᵥ (y - colSubmatrix A (∅ ∪ N) *ᵥ genieLSOn A (∅ ∪ N) y)‖ <
      γ * (1 - maxOffSupportERC A ∅ N) := by
    rwa [maxOffSupportERC_empty_known, Finset.empty_union]
  have huniq := lemma2_restrictedModBpdnMin_isUniqueModBpdnGlobalMin
    (Finset.disjoint_empty_left N) hfull_union hγ y hcond
  rw [Finset.empty_union] at huniq
  exact ⟨huniq, restrictedModBpdnMin_eq_zero_of_notMem A ∅ N γ y⟩

/-- **BPDN $\ell_\infty$ Reconstruction Error Bound** (Section II-B lines 134–136, equation (12)):
if $A_N$ has full column rank, $\gamma \ge 0$, $\mathrm{supp}(x) \subseteq N$, and the BPDN Exact
Recovery Condition (11) holds for $y = A x + w$, then any global minimizer
$\tilde{b}_{\mathrm{BPDN}}$ of the BPDN objective satisfies
$\|\tilde{b}_{\mathrm{BPDN}} - x\|_\infty \le \gamma \|(A_N^H A_N)^{-1}\|_\infty +
\|(A_N^H A_N)^{-1} A_N^H\|_\infty \|w\|_\infty$. -/
theorem bpdn_lInf_bound [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {N : Finset J} (hfull : HasFullColRank A N) {γ : ℝ} (hγ : 0 ≤ γ)
    {x : J → 𝕜} (hx : ∀ j ∉ N, x j = 0) (w : I → 𝕜)
    (herc :
      ‖Aᴴ *ᵥ (noisyMeasurement A x w -
        colSubmatrix A N *ᵥ genieLSOn A N (noisyMeasurement A x w))‖ <
        γ * (1 - bpdnMaxOffSupportERC A N))
    {bBpdn : J → 𝕜} (hmin : IsModBpdnGlobalMin A ∅ γ (noisyMeasurement A x w) bBpdn) :
    ‖bBpdn - x‖ ≤
      γ * ‖(gramSubmatrix A N)⁻¹‖ +
        ‖(gramSubmatrix A N)⁻¹ * (colSubmatrix A N)ᴴ‖ * ‖w‖ := by
  classical
  have hfull_union : HasFullColRank A (∅ ∪ N) := by rwa [Finset.empty_union]
  have hx_union : ∀ j ∉ (∅ : Finset J) ∪ N, x j = 0 := by rwa [Finset.empty_union]
  have hcond : ‖Aᴴ *ᵥ (noisyMeasurement A x w -
      colSubmatrix A (∅ ∪ N) *ᵥ genieLSOn A (∅ ∪ N) (noisyMeasurement A x w))‖ <
      γ * (1 - maxOffSupportERC A ∅ N) := by
    rwa [maxOffSupportERC_empty_known, Finset.empty_union]
  have hbound := theorem1_part2_lInf_bound
    (Finset.disjoint_empty_left N) hfull_union hγ hx_union w hcond hmin
  have hfac := modBpdnLInfFactor_empty_known A N
  rw [modBpdnLInfFactor_def, blockInvTop_def, blockInvBot_def] at hfac
  rwa [hfac, Finset.empty_union] at hbound

/-- **BPDN Computable $\ell_2$ Reconstruction Error Bound** (Section II-B lines 124 and 137–140):
under the hypotheses of `bpdn_lInf_bound`,
$\|\tilde{b}_{\mathrm{BPDN}} - x\|_2 \le \|(A_N^H A_N)^{-1} A_N^H\|_2 \|w\|_2 +
\gamma \sqrt{|N|} \|(A_N^H A_N)^{-1}\|_2$. -/
theorem bpdn_l2_computable_bound [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {N : Finset J} (hfull : HasFullColRank A N) {γ : ℝ} (hγ : 0 ≤ γ)
    {x : J → 𝕜} (hx : ∀ j ∉ N, x j = 0) (w : I → 𝕜)
    (herc :
      ‖Aᴴ *ᵥ (noisyMeasurement A x w -
        colSubmatrix A N *ᵥ genieLSOn A N (noisyMeasurement A x w))‖ <
        γ * (1 - bpdnMaxOffSupportERC A N))
    {bBpdn : J → 𝕜} (hmin : IsModBpdnGlobalMin A ∅ γ (noisyMeasurement A x w) bBpdn) :
    ‖WithLp.toLp 2 (bBpdn - x)‖ ≤
      Matrix.l2OpNorm ((gramSubmatrix A N)⁻¹ * (colSubmatrix A N)ᴴ) * ‖WithLp.toLp 2 w‖ +
        γ * Real.sqrt N.card * Matrix.l2OpNorm (gramSubmatrix A N)⁻¹ := by
  have hfull_union : HasFullColRank A (∅ ∪ N) := by rwa [Finset.empty_union]
  have hx_union : ∀ j ∉ (∅ : Finset J) ∪ N, x j = 0 := by rwa [Finset.empty_union]
  have hcond : ‖Aᴴ *ᵥ (noisyMeasurement A x w -
      colSubmatrix A (∅ ∪ N) *ᵥ genieLSOn A (∅ ∪ N) (noisyMeasurement A x w))‖ <
      γ * (1 - maxOffSupportERC A ∅ N) := by
    rwa [maxOffSupportERC_empty_known, Finset.empty_union]
  have hbound := theorem1_part2_l2_computable_bound
    (Finset.disjoint_empty_left N) hfull_union hγ hx_union w hcond hmin
  have hfac := modBpdnL2MatrixFactor_empty_known A N
  rw [modBpdnL2MatrixFactor_def, blockInvTop_def, blockInvBot_def] at hfac
  rwa [hfac, Finset.empty_union] at hbound

/-- **BPDN RIP $\ell_2$ Reconstruction Error Bound** (Section II-B lines 137–140, equation (13)):
if $A$ satisfies the RIP of order $|N|$ with $\delta_{|N|} < 1$, $\gamma \ge 0$,
$\mathrm{supp}(x) \subseteq N$, and the BPDN Exact Recovery Condition (11) holds for $y = A x + w$,
then any global minimizer $\tilde{b}_{\mathrm{BPDN}}$ of the BPDN objective satisfies
$\|\tilde{b}_{\mathrm{BPDN}} - x\|_2 \le \gamma \sqrt{|N|} \frac{1}{1 - \delta_{|N|}} +
\frac{\|w\|_2}{\sqrt{1 - \delta_{|N|}}}$. -/
theorem bpdn_l2_rip_bound [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {N : Finset J} {δN γ : ℝ}
    (hrip : Matrix.IsRCLikeRestrictedIsometry A N.card δN) (hδN : δN < 1) (hγ : 0 ≤ γ)
    {x : J → 𝕜} (hx : ∀ j ∉ N, x j = 0) (w : I → 𝕜)
    (herc :
      ‖Aᴴ *ᵥ (noisyMeasurement A x w -
        colSubmatrix A N *ᵥ genieLSOn A N (noisyMeasurement A x w))‖ <
        γ * (1 - bpdnMaxOffSupportERC A N))
    {bBpdn : J → 𝕜} (hmin : IsModBpdnGlobalMin A ∅ γ (noisyMeasurement A x w) bBpdn) :
    ‖WithLp.toLp 2 (bBpdn - x)‖ ≤
      γ * Real.sqrt N.card * (1 / (1 - δN)) + ‖WithLp.toLp 2 w‖ / Real.sqrt (1 - δN) := by
  classical
  have hcomp := bpdn_l2_computable_bound (hasFullColRank_of_rip hrip hδN) hγ hx w herc hmin
  have hnoise := mul_le_mul_of_nonneg_right
    (l2OpNorm_gramSubmatrix_inv_mul_conjTranspose_le hrip hδN) (norm_nonneg (WithLp.toLp 2 w))
  rw [one_div_mul_eq_div] at hnoise
  have hinv := mul_le_mul_of_nonneg_left
    (l2OpNorm_gramSubmatrix_inv_le hrip hδN) (mul_nonneg hγ (Real.sqrt_nonneg N.card))
  linarith

end StandardBPDN

/-! ### 2. Completely Known Support ($\Delta = \emptyset$), Critical $\gamma^*$, and Numerical
Comparison -/

section KnownSupportAndComparison

variable {𝕜 I J K : Type*} [RCLike 𝕜]

private lemma linftyOpNorm_empty_right [Fintype I] (M : Matrix I (∅ : Finset K) 𝕜) :
    ‖M‖ = 0 := by
  have h0 : M = 0 := by ext i ⟨j, hj⟩; exact (Finset.notMem_empty j hj).elim
  rw [h0, norm_zero]

private lemma l2OpNorm_empty_right [Fintype I] [DecidableEq K] (M : Matrix I (∅ : Finset K) 𝕜) :
    Matrix.l2OpNorm M = 0 := by
  have h0 : M = 0 := by ext i ⟨j, hj⟩; exact (Finset.notMem_empty j hj).elim
  rw [h0, Matrix.l2OpNorm_zero]

/-- When the unknown support $\Delta = \emptyset$, the $\ell_\infty$ bound factor
`modBpdnLInfFactor A T ∅` equals $0$ (Section III, line 196). -/
theorem modBpdnLInfFactor_empty_unknown [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) :
    modBpdnLInfFactor A T ∅ = 0 := by
  rw [modBpdnLInfFactor_def, blockInvTop_def, blockInvBot_def,
    linftyOpNorm_empty_right, linftyOpNorm_empty_right, max_self]

/-- When the unknown support $\Delta = \emptyset$, the $\ell_2$ bound factor
`modBpdnL2MatrixFactor A T ∅` equals $0$ (Section III, line 196). -/
theorem modBpdnL2MatrixFactor_empty_unknown [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) :
    modBpdnL2MatrixFactor A T ∅ = 0 := by
  rw [modBpdnL2MatrixFactor_def, blockInvTop_def, blockInvBot_def,
    l2OpNorm_empty_right, l2OpNorm_empty_right, zero_pow two_ne_zero, add_zero, Real.sqrt_zero]

/-- When the unknown support $\Delta = \emptyset$, the off-support ERC quantity
`maxOffSupportERC A T ∅` equals $0$. -/
theorem maxOffSupportERC_empty_unknown [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T : Finset J) :
    maxOffSupportERC A T ∅ = 0 := by
  refine le_antisymm
    ((maxOffSupportERC_le_iff le_rfl).mpr fun ω _ ↦ ?_)
    (maxOffSupportERC_nonneg A T ∅)
  have h0 : offSupportERCVec A T ∅ ω = 0 :=
    funext fun ⟨j, hj⟩ ↦ (Finset.notMem_empty j hj).elim
  rw [h0]; exact norm_zero.le

/-- When the unknown support $\Delta = \emptyset$ ($|\Delta| = 0$), both the $\ell_\infty$ error
$\|\tilde{b} - c\|_\infty$ and its Lemma 1 upper bound vanish, so any support-restricted minimizer
$\tilde{b}$ on $T$ equals the genie-aided least-squares estimate $c = \mathrm{genieLS}\,A\,T\,y$
(Section III, line 196). -/
theorem eq_genieLS_of_isModBpdnSupportMin_empty_unknown [Fintype I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {T : Finset J} (hfull : HasFullColRank A T)
    {γ : ℝ} (hγ : 0 ≤ γ) {y : I → 𝕜} {bTilde : J → 𝕜}
    (hmin : IsModBpdnSupportMin A T T γ y bTilde) :
    ‖bTilde - genieLS A T y‖ = 0 ∧ bTilde = genieLS A T y := by
  classical
  have hfull_union : HasFullColRank A (T ∪ ∅) := by
    rw [Finset.union_empty]; exact hfull
  have hmin_union : IsModBpdnSupportMin A T (T ∪ ∅) γ y bTilde := by
    rw [Finset.union_empty]; exact hmin
  have hbound :=
    lemma1_lInf_bound_factor (Finset.disjoint_empty_right T) hfull_union hγ hmin_union
  rw [modBpdnLInfFactor_empty_unknown, mul_zero, Finset.union_empty] at hbound
  have hnorm0 : ‖bTilde - genieLS A T y‖ = 0 :=
    le_antisymm hbound (norm_nonneg _)
  exact ⟨hnorm0, sub_eq_zero.mp (norm_eq_zero.mp hnorm0)⟩

/-- When $\Delta = \emptyset$, the canonical support-restricted minimizer
`restrictedModBpdnMin A T T γ y` coincides with the genie-aided least-squares estimator
`genieLS A T y` (Section III, line 196). -/
theorem restrictedModBpdnMin_empty_unknown_eq_genieLS [Fintype I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {T : Finset J} (hfull : HasFullColRank A T)
    {γ : ℝ} (hγ : 0 ≤ γ) (y : I → 𝕜) :
    restrictedModBpdnMin A T T γ y = genieLS A T y :=
  (eq_genieLS_of_isModBpdnSupportMin_empty_unknown hfull hγ
    (restrictedModBpdnMin_isModBpdnSupportMin T y hfull hγ)).2

/-- Critical regularization threshold
$\gamma^* = \frac{\|A^H (y - A_{N_e} c_{N_e})\|_\infty}{1 - \max_{\omega \notin N_e}
\|(A_\Delta^H M A_\Delta)^{-1} A_\Delta^H M A_\omega\|_1}$ from Section III (unnumbered display,
lines 164–167): the infimum of all $\gamma$ satisfying the Exact Recovery Condition (7). -/
noncomputable def criticalGamma [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) (y : I → 𝕜) : ℝ :=
  ‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ /
    (1 - maxOffSupportERC A T Δ)

/-- Definitional unfolding of `criticalGamma`. -/
lemma criticalGamma_def [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (T Δ : Finset J) (y : I → 𝕜) :
    criticalGamma A T Δ y =
      ‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ /
        (1 - maxOffSupportERC A T Δ) := by
  unfold criticalGamma; rfl

/-- When $\mathrm{maxOffSupportERC}\,A\,T\,\Delta < 1$, the critical threshold $\gamma^*$ is
nonnegative and the Exact Recovery Condition (7) holds if and only if $\gamma > \gamma^*$. -/
theorem erc_cond_iff_criticalGamma_lt [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {T Δ : Finset J}
    (herc : maxOffSupportERC A T Δ < 1) (y : I → 𝕜) (γ : ℝ) :
    0 ≤ criticalGamma A T Δ y ∧
      (‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ <
        γ * (1 - maxOffSupportERC A T Δ) ↔
        criticalGamma A T Δ y < γ) := by
  have hpos : 0 < 1 - maxOffSupportERC A T Δ := sub_pos.mpr herc
  refine ⟨div_nonneg (norm_nonneg _) hpos.le, ?_⟩
  rw [criticalGamma_def, div_lt_iff₀ hpos]

/-- **Section II-B Worked Numerical Noise-Factor Note** (Section II-B, line 141 of
`ModifiedBPDN.tex`): for $\delta_{|N|} = 0.5$, the noise amplification factor
$\frac{1}{\sqrt{1 - \delta_{|N|}}}$ in equations (10) and (13) equals $\sqrt{2} > 1.41 > 0.7$,
correcting the paper's arithmetic typo $0.7 \|w\|_2$ (which came from evaluating
$\sqrt{0.5} \approx 0.707$ rather than $1/\sqrt{0.5}$). -/
theorem section2b_noise_factor_erratum :
    1 / Real.sqrt (1 - (0.5 : ℝ)) = Real.sqrt 2 ∧
      (1.41 : ℝ) < 1 / Real.sqrt (1 - (0.5 : ℝ)) ∧
      (0.7 : ℝ) < 1 / Real.sqrt (1 - (0.5 : ℝ)) := by
  have heq : 1 / Real.sqrt (1 - (0.5 : ℝ)) = Real.sqrt 2 := by
    have hsub : (1 - (0.5 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    rw [hsub, Real.sqrt_inv, one_div, inv_inv]
  have hgt : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨heq, heq.symm ▸ hgt, heq.symm ▸ (by linarith)⟩

/-- Worked numerical RIP comparison between Modified-BPDN and BPDN from Section II-B (line 141,
with the sharp repaired $\sqrt{|\Delta|}$ factor from equation (10)): under $\delta_{|N|} = 0.5$,
$\delta_{|\Delta|} = 0.1$, $\theta_{|T|, |\Delta|} = 0.2$, and $|\Delta| = \frac{1}{10}|N|$ (with
$\delta_{|T|} \le 0.5$):
1. The BPDN leading RIP factor $\frac{1}{1 - \delta_{|N|}}$ equals $2$.
2. The Modified-BPDN RIP matrix factor
   $\sqrt{\frac{\theta_{|T|, |\Delta|}^2}{(1 - \delta_{|T|})^2} + 1} \cdot
   \frac{1}{1 - \delta_{|\Delta|} - \theta_{|T|, |\Delta|}^2 / (1 - \delta_{|T|})}$ is strictly
   less than $1.32$.
3. Whenever $0 < \gamma_{\mathrm{modBPDN}} \le \gamma_{\mathrm{BPDN}}$ and $|N| > 0$, the
   Modified-BPDN signal-penalty term is strictly smaller than $2 \gamma_{\mathrm{BPDN}}
   \sqrt{|N|}$. -/
theorem section2b_numerical_comparison {δT γMod γBpdn cardN cardΔ : ℝ}
    (hδT_le : δT ≤ 0.5)
    (hcardΔ : cardΔ = (1 / 10 : ℝ) * cardN) (hcardN : 0 < cardN)
    (hγ_pos : 0 < γMod) (hγ_le : γMod ≤ γBpdn) :
    let δN : ℝ := 0.5
    let δΔ : ℝ := 0.1
    let θ : ℝ := 0.2
    let bpdnFactor : ℝ := 1 / (1 - δN)
    let modFactor : ℝ :=
      Real.sqrt (θ ^ 2 / (1 - δT) ^ 2 + 1) * (1 / (1 - δΔ - θ ^ 2 / (1 - δT)))
    bpdnFactor = 2 ∧
      modFactor < 1.32 ∧
      γMod * Real.sqrt cardΔ * modFactor < γBpdn * Real.sqrt cardN * bpdnFactor := by
  dsimp only
  have h1_δT : 0.5 ≤ 1 - δT := by linarith
  have hquot1 : (0.2 : ℝ) ^ 2 / (1 - δT) ≤ (0.2 : ℝ) ^ 2 / 0.5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1_δT
  have hquot2 : (0.2 : ℝ) ^ 2 / (1 - δT) ^ 2 ≤ (0.2 : ℝ) ^ 2 / (0.5 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) h1_δT 2)
  have hrad_le : (0.2 : ℝ) ^ 2 / (1 - δT) ^ 2 + 1 ≤ 29 / 25 := by linarith
  have hsqrt_le : Real.sqrt ((0.2 : ℝ) ^ 2 / (1 - δT) ^ 2 + 1) ≤ 5.39 / 5 := by
    have h29 : (29 / 25 : ℝ) ≤ (5.39 / 5) ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt (hrad_le.trans h29)).trans_eq (Real.sqrt_sq (by norm_num))
  have hdenom_ge : (4.1 / 5 : ℝ) ≤ 1 - 0.1 - (0.2 : ℝ) ^ 2 / (1 - δT) := by linarith
  have hinv_le : 1 / (1 - 0.1 - (0.2 : ℝ) ^ 2 / (1 - δT)) ≤ 5 / 4.1 :=
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4.1 / 5) hdenom_ge).trans (by norm_num)
  have hmod_lt :
      Real.sqrt ((0.2 : ℝ) ^ 2 / (1 - δT) ^ 2 + 1) *
        (1 / (1 - 0.1 - (0.2 : ℝ) ^ 2 / (1 - δT))) < 1.32 := by
    calc Real.sqrt ((0.2 : ℝ) ^ 2 / (1 - δT) ^ 2 + 1) *
          (1 / (1 - 0.1 - (0.2 : ℝ) ^ 2 / (1 - δT)))
      _ ≤ (5.39 / 5) * (5 / 4.1) :=
          mul_le_mul hsqrt_le hinv_le
            (one_div_nonneg.mpr (by linarith)) (by norm_num)
      _ < 1.32 := by norm_num
  have hbpdn_eq : (1 / (1 - 0.5) : ℝ) = 2 := by norm_num
  refine ⟨hbpdn_eq, hmod_lt, ?_⟩
  have hsqrt_N_pos : 0 < Real.sqrt cardN := Real.sqrt_pos.mpr hcardN
  have hsqrt_Δ_lt : Real.sqrt cardΔ < Real.sqrt cardN := by
    rw [hcardΔ]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  calc γMod * Real.sqrt cardΔ *
        (Real.sqrt ((0.2 : ℝ) ^ 2 / (1 - δT) ^ 2 + 1) *
          (1 / (1 - 0.1 - (0.2 : ℝ) ^ 2 / (1 - δT))))
    _ ≤ γMod * Real.sqrt cardΔ * 1.32 :=
        mul_le_mul_of_nonneg_left hmod_lt.le (mul_nonneg hγ_pos.le (Real.sqrt_nonneg _))
    _ < γMod * Real.sqrt cardN * 1.32 := by
        have h1 : γMod * Real.sqrt cardΔ < γMod * Real.sqrt cardN :=
          mul_lt_mul_of_pos_left hsqrt_Δ_lt hγ_pos
        linarith
    _ ≤ γBpdn * Real.sqrt cardN * 1.32 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hγ_le hsqrt_N_pos.le) (by norm_num)
    _ < γBpdn * Real.sqrt cardN * (1 / (1 - 0.5)) := by
        have hγB_pos : 0 < γBpdn * Real.sqrt cardN := mul_pos (hγ_pos.trans_le hγ_le) hsqrt_N_pos
        rw [hbpdn_eq]
        linarith

end KnownSupportAndComparison

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses (Real and Complex / RIP+ROC) -/

section NonVacuityWitness

/-- Concrete underdetermined $3 \times 4$ measurement matrix $A \in \mathbb{R}^{3 \times 4}$
whose first three columns form $I_3$ and whose fourth column is $(1/4, 0, 0)^T$. -/
noncomputable def witnessMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  fun i j ↦ if j.1 < 3 then if i.1 = j.1 then 1 else 0 else if i.1 = 0 then (1 / 4 : ℝ) else 0

/-- Definitional unfolding of `witnessMatrix`. -/
lemma witnessMatrix_def :
    witnessMatrix = fun (i : Fin 3) (j : Fin 4) ↦
      if j.1 < 3 then if i.1 = j.1 then 1 else 0 else if i.1 = 0 then (1 / 4 : ℝ) else 0 := by
  unfold witnessMatrix; rfl

/-- Known support part $T = \{0, 1\} \subseteq \mathrm{Fin}\,4$. -/
def witnessKnownSupport : Finset (Fin 4) := {0, 1}

/-- Definitional unfolding of `witnessKnownSupport`. -/
lemma witnessKnownSupport_def : witnessKnownSupport = ({0, 1} : Finset (Fin 4)) := by
  unfold witnessKnownSupport; rfl

/-- Unknown support part $\Delta = \{2\} \subseteq \mathrm{Fin}\,4$. -/
def witnessUnknownSupport : Finset (Fin 4) := {2}

/-- Definitional unfolding of `witnessUnknownSupport`. -/
lemma witnessUnknownSupport_def : witnessUnknownSupport = ({2} : Finset (Fin 4)) := by
  unfold witnessUnknownSupport; rfl

/-- Error in known support $\Delta_e = \{1\} \subseteq T$. -/
def witnessErrorSupport : Finset (Fin 4) := {1}

/-- Definitional unfolding of `witnessErrorSupport`. -/
lemma witnessErrorSupport_def : witnessErrorSupport = ({1} : Finset (Fin 4)) := by
  unfold witnessErrorSupport; rfl

/-- Sparse signal $x = (2, 0, -1, 0)^T \in \mathbb{R}^4$ supported on $N = \{0, 2\}$. -/
def witnessSignal : Fin 4 → ℝ
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => 0

/-- Definitional unfolding of `witnessSignal`. -/
lemma witnessSignal_def (j : Fin 4) :
    witnessSignal j = match j with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => 0 := by
  unfold witnessSignal; rfl

/-- Nonzero measurement noise $w = (1/10, -1/10, 1/10)^T \in \mathbb{R}^3$. -/
noncomputable def witnessNoise : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 / 10 | ⟨1, _⟩ => -1 / 10 | ⟨2, _⟩ => 1 / 10

/-- Definitional unfolding of `witnessNoise`. -/
lemma witnessNoise_def (i : Fin 3) :
    witnessNoise i = match i with | ⟨0, _⟩ => 1 / 10 | ⟨1, _⟩ => -1 / 10 | ⟨2, _⟩ => 1 / 10 := by
  unfold witnessNoise; rfl

private lemma colSubmatrix_entry {𝕜 I J : Type*} (A : Matrix I J 𝕜) (S : Finset J)
    (i : I) (j : S) : colSubmatrix A S i j = A i j.1 := rfl

private lemma colSubmatrix_witness_mulVec_apply
    {S : Finset (Fin 4)} (hS : ∀ j ∈ S, j.1 < 3) (u : S → ℝ) (j : S) :
    (colSubmatrix witnessMatrix S *ᵥ u) ⟨j.1.1, hS j.1 j.2⟩ = u j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · have hlt : j.1.1 < 3 := hS j.1 j.2
    rw [colSubmatrix_entry]; simp [witnessMatrix_def, hlt]
  · rintro ⟨k, hkS⟩ _ hne
    have hlt : k.1 < 3 := hS k hkS
    have hjk : j.1.1 ≠ k.1 := fun heq ↦ hne (Subtype.ext (Fin.ext heq.symm))
    rw [colSubmatrix_entry]; simp [witnessMatrix_def, hlt, hjk]
  · intro hnot; exact (hnot (Finset.mem_univ j)).elim

private lemma hasFullColRank_witness_of_lt3 {S : Finset (Fin 4)} (hS : ∀ j ∈ S, j.1 < 3) :
    HasFullColRank witnessMatrix S := by
  rw [hasFullColRank_def]; intro u v huv; ext j
  rw [← colSubmatrix_witness_mulVec_apply hS u j,
    ← colSubmatrix_witness_mulVec_apply hS v j, huv]

private lemma witness_genieLS_residual_eq_zero (y : Fin 3 → ℝ) :
    y - colSubmatrix witnessMatrix (witnessKnownSupport ∪ witnessUnknownSupport) *ᵥ
      genieLSOn witnessMatrix (witnessKnownSupport ∪ witnessUnknownSupport) y = 0 := by
  set Ne := witnessKnownSupport ∪ witnessUnknownSupport
  have hNe : ∀ j ∈ Ne, j.1 < 3 := fun j hj ↦ by
    dsimp only [Ne] at hj; rw [witnessKnownSupport_def, witnessUnknownSupport_def] at hj
    fin_cases j <;> revert hj <;> decide
  have horth := colSubmatrix_conjTranspose_mulVec_sub_genieLS (hasFullColRank_witness_of_lt3 hNe) y
  ext i
  have hi_mem : (⟨i.1, by omega⟩ : Fin 4) ∈ Ne := by
    dsimp only [Ne]; rw [witnessKnownSupport_def, witnessUnknownSupport_def]
    fin_cases i <;> decide
  have h0 := congrFun horth ⟨⟨i.1, by omega⟩, hi_mem⟩
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single i] at h0
  · have hlt : i.1 < 3 := i.2
    rw [Matrix.conjTranspose_apply, colSubmatrix_entry] at h0
    have h1 : witnessMatrix i ⟨i.1, by omega⟩ = 1 := by simp [witnessMatrix_def, hlt]
    simpa [h1] using h0
  · intro k _ hki
    have hlt : i.1 < 3 := i.2
    have hik : k.1 ≠ i.1 := fun heq ↦ hki (Fin.ext heq)
    rw [Matrix.conjTranspose_apply, colSubmatrix_entry]; simp [witnessMatrix_def, hlt, hik]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

private lemma witness_offSupportERCVec_three_eq_zero :
    offSupportERCVec witnessMatrix witnessKnownSupport witnessUnknownSupport 3 = 0 := by
  have hT : ∀ j ∈ witnessKnownSupport, j.1 < 3 := fun j hj ↦ by
    rw [witnessKnownSupport_def] at hj; fin_cases j <;> revert hj <;> decide
  have hfullT := hasFullColRank_witness_of_lt3 hT
  have h0_mem : (0 : Fin 4) ∈ witnessKnownSupport := by rw [witnessKnownSupport_def]; decide
  have hcol3 : colVec witnessMatrix 3 = colSubmatrix witnessMatrix witnessKnownSupport *ᵥ
      Pi.single ⟨0, h0_mem⟩ (1 / 4 : ℝ) := by
    ext i; rw [colVec_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, h0_mem⟩]
    · rw [colSubmatrix_entry, Pi.single_eq_same]; fin_cases i <;> simp [witnessMatrix_def]
    · rintro ⟨k, hk⟩ _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hproj0 :
      projComplMatrix witnessMatrix witnessKnownSupport *ᵥ colVec witnessMatrix 3 = 0 := by
    rw [hcol3, Matrix.mulVec_mulVec, projComplMatrix_mul_colSubmatrix hfullT, Matrix.zero_mulVec]
  rw [offSupportERCVec_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hproj0, Matrix.mulVec_zero, Matrix.mulVec_zero]

private lemma witness_maxOffSupportERC_eq_zero :
    maxOffSupportERC witnessMatrix witnessKnownSupport witnessUnknownSupport = 0 := by
  refine le_antisymm
    ((maxOffSupportERC_le_iff le_rfl).mpr fun ω hω ↦ ?_) (maxOffSupportERC_nonneg _ _ _)
  have hω3 : ω = 3 := by
    rw [witnessKnownSupport_def, witnessUnknownSupport_def] at hω
    fin_cases ω <;> revert hω <;> decide
  rw [hω3, witness_offSupportERCVec_three_eq_zero]; exact norm_zero.le

/-- **Real Intended-Domain Joint Non-Vacuity Theorem**: the concrete underdetermined $3 \times 4$
real compressive sensing system (`witnessMatrix`, `witnessKnownSupport`, `witnessUnknownSupport`,
`witnessErrorSupport`, `witnessSignal`, `witnessNoise`, $\gamma = 1$) satisfies all hypotheses and
conclusions of Theorem 1 simultaneously. -/
theorem theorem1_intended_domain_nonvacuous :
    let A := witnessMatrix
    let T := witnessKnownSupport
    let Δ := witnessUnknownSupport
    let Δe := witnessErrorSupport
    let x := witnessSignal
    let w := witnessNoise
    let γ : ℝ := 1
    let y := noisyMeasurement A x w
    let bTilde := restrictedModBpdnMin A T (T ∪ Δ) γ y
    Fintype.card (Fin 3) < Fintype.card (Fin 4) ∧
      T.Nonempty ∧ Δ.Nonempty ∧ Δe.Nonempty ∧
      (trueSupport T Δ Δe).Nonempty ∧ (T ∪ Δ)ᶜ.Nonempty ∧
      x ≠ 0 ∧ w ≠ 0 ∧
      IsValidSupportSplit T Δ Δe ∧
      (∀ j ∉ trueSupport T Δ Δe, x j = 0) ∧
      HasFullColRank A (T ∪ Δ) ∧
      ‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ <
        γ * (1 - maxOffSupportERC A T Δ) ∧
      IsUniqueModBpdnGlobalMin A T γ y bTilde ∧
      (∀ j ∉ T ∪ Δ, bTilde j = 0) ∧
      ‖bTilde - x‖ ≤
        γ * modBpdnLInfFactor A T Δ +
          ‖(gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ‖ * ‖w‖ ∧
      ‖WithLp.toLp 2 (bTilde - x)‖ ≤
        Matrix.l2OpNorm ((gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ) *
          ‖WithLp.toLp 2 w‖ +
        γ * Real.sqrt Δ.card * modBpdnL2MatrixFactor A T Δ := by
  dsimp only
  have hsplit :
      IsValidSupportSplit witnessKnownSupport witnessUnknownSupport witnessErrorSupport := by
    rw [isValidSupportSplit_iff, witnessKnownSupport_def, witnessUnknownSupport_def,
      witnessErrorSupport_def]; decide
  have hx_supp :
      ∀ j ∉ trueSupport witnessKnownSupport witnessUnknownSupport witnessErrorSupport,
        witnessSignal j = 0 := fun j hj ↦ by
    rw [trueSupport_def, witnessKnownSupport_def, witnessUnknownSupport_def,
      witnessErrorSupport_def] at hj
    fin_cases j
    · exfalso; revert hj; decide
    · rw [witnessSignal_def]
    · exfalso; revert hj; decide
    · rw [witnessSignal_def]
  have hfull : HasFullColRank witnessMatrix (witnessKnownSupport ∪ witnessUnknownSupport) :=
    hasFullColRank_witness_of_lt3 fun j hj ↦ by
      rw [witnessKnownSupport_def, witnessUnknownSupport_def] at hj
      fin_cases j <;> revert hj <;> decide
  set y := noisyMeasurement witnessMatrix witnessSignal witnessNoise
  have hcond :
      ‖witnessMatrixᴴ *ᵥ
        (y - colSubmatrix witnessMatrix (witnessKnownSupport ∪ witnessUnknownSupport) *ᵥ
          genieLSOn witnessMatrix (witnessKnownSupport ∪ witnessUnknownSupport) y)‖ <
        (1 : ℝ) *
          (1 - maxOffSupportERC witnessMatrix witnessKnownSupport witnessUnknownSupport) := by
    rw [witness_genieLS_residual_eq_zero y, Matrix.mulVec_zero, norm_zero,
      witness_maxOffSupportERC_eq_zero]; norm_num
  have hthm1 := theorem1_modBpdn_recovery hsplit hfull zero_le_one hx_supp witnessNoise hcond
  refine ⟨by decide, ⟨0, by rw [witnessKnownSupport_def]; decide⟩,
    ⟨2, by rw [witnessUnknownSupport_def]; decide⟩,
    ⟨1, by rw [witnessErrorSupport_def]; decide⟩,
    ⟨0, by rw [trueSupport_def, witnessKnownSupport_def, witnessUnknownSupport_def,
      witnessErrorSupport_def]; decide⟩,
    ⟨3, by rw [witnessKnownSupport_def, witnessUnknownSupport_def]; decide⟩,
    fun h ↦ by have h0 := congrFun h 0; rw [witnessSignal_def] at h0; norm_num at h0,
    fun h ↦ by have h0 := congrFun h 0; rw [witnessNoise_def] at h0; norm_num at h0,
    hsplit, hx_supp, hfull, hcond, hthm1.1, hthm1.2.1, hthm1.2.2.1, hthm1.2.2.2⟩

/-- Concrete underdetermined $4 \times 5$ unit-column-norm sensing matrix
$A = [I_4 \mid (\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})^T]$ over `[RCLike 𝕜]`,
satisfying RIP of order $1$ with $\delta_1 = 0$, RIP of order $2$ with $\delta_2 = \tfrac{1}{2}$,
and restricted orthogonality of orders $(1, 1)$ with $\theta_{1,1} = \tfrac{1}{2}$. -/
noncomputable def ripWitnessMatrix (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 4) (Fin 5) 𝕜 :=
  fun i j ↦ if j.1 < 4 then if i.1 = j.1 then 1 else 0 else (1 / 2 : 𝕜)

/-- Definitional unfolding of `ripWitnessMatrix`. -/
lemma ripWitnessMatrix_def (𝕜 : Type*) [RCLike 𝕜] :
    ripWitnessMatrix 𝕜 = fun (i : Fin 4) (j : Fin 5) ↦
      if j.1 < 4 then if i.1 = j.1 then 1 else 0 else (1 / 2 : 𝕜) := by
  unfold ripWitnessMatrix; rfl

/-- Complex sparse signal $x = (0, 2 + i, 0, 0, 0)^T \in \mathbb{C}^5$ supported on $N = \{1\}$. -/
noncomputable def ripWitnessSignal : Fin 5 → ℂ :=
  fun j ↦ if j = 1 then (2 : ℂ) + Complex.I else 0

/-- Definitional unfolding of `ripWitnessSignal`. -/
lemma ripWitnessSignal_def :
    ripWitnessSignal = fun j : Fin 5 ↦ if j = 1 then (2 : ℂ) + Complex.I else 0 := by
  unfold ripWitnessSignal; rfl

/-- Complex off-support measurement noise $w = (0, 0, \tfrac{i}{10}, 0)^T \in \mathbb{C}^4$. -/
noncomputable def ripWitnessNoise : Fin 4 → ℂ :=
  fun i ↦ if i = 2 then (1 / 10 : ℂ) * Complex.I else 0

/-- Definitional unfolding of `ripWitnessNoise`. -/
lemma ripWitnessNoise_def :
    ripWitnessNoise = fun i : Fin 4 ↦ if i = 2 then (1 / 10 : ℂ) * Complex.I else 0 := by
  unfold ripWitnessNoise; rfl

private lemma castSucc_ne_four (i : Fin 4) : i.castSucc ≠ (4 : Fin 5) :=
  Fin.castSucc_ne_last i

private lemma ripWitness_toLp2_sq {K 𝕜 : Type*} [Fintype K] [RCLike 𝕜] (v : K → 𝕜) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : K, ‖v j‖ ^ 2 := by
  simpa using (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v))

private lemma ripWitnessMatrix_mulVec_apply {𝕜 : Type*} [RCLike 𝕜]
    (v : Fin 5 → 𝕜) (i : Fin 4) :
    (ripWitnessMatrix 𝕜 *ᵥ v) i = v i.castSucc + (1 / 2 : 𝕜) * v 4 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  fin_cases i <;> simp [ripWitnessMatrix_def]

private lemma ripWitnessMatrix_norm_sq {𝕜 : Type*} [RCLike 𝕜] (v : Fin 5 → 𝕜) :
    ‖WithLp.toLp 2 (ripWitnessMatrix 𝕜 *ᵥ v)‖ ^ 2 =
      ‖WithLp.toLp 2 v‖ ^ 2 + ∑ i : Fin 4, RCLike.re (star (v i.castSucc) * v 4) := by
  rw [ripWitness_toLp2_sq, ripWitness_toLp2_sq]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  have hterm : ∀ i : Fin 4,
      ‖(ripWitnessMatrix 𝕜 *ᵥ v) i‖ ^ 2 =
        ‖v i.castSucc‖ ^ 2 + RCLike.re (star (v i.castSucc) * v 4) + (1 / 4 : ℝ) * ‖v 4‖ ^ 2 := by
    intro i; rw [ripWitnessMatrix_mulVec_apply]
    set a : 𝕜 := v i.castSucc; set b : 𝕜 := v 4
    have hre_sq : ∀ z : 𝕜, RCLike.re (star z * z) = ‖z‖ ^ 2 := fun z ↦ by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hhalf_coe : (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) := by push_cast; rfl
    have hhalf_star : star ((1 / 2 : 𝕜)) = (1 / 2 : 𝕜) := by
      rw [hhalf_coe, RCLike.star_def, RCLike.conj_ofReal]
    have hre_half : ∀ z : 𝕜, RCLike.re ((1 / 2 : 𝕜) * z) = (1 / 2 : ℝ) * RCLike.re z := fun z ↦ by
      rw [hhalf_coe, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
    have hre_symm : RCLike.re (star b * a) = RCLike.re (star a * b) := by
      have h : star b * a = star (star a * b) := by simp [star_mul]
      rw [h, RCLike.star_def, RCLike.conj_re]
    rw [← hre_sq (a + (1 / 2 : 𝕜) * b)]
    have hexp : star (a + (1 / 2 : 𝕜) * b) * (a + (1 / 2 : 𝕜) * b) =
        star a * a + (1 / 2 : 𝕜) * (star a * b) + (1 / 2 : 𝕜) * (star b * a) +
          (1 / 2 : 𝕜) * ((1 / 2 : 𝕜) * (star b * b)) := by
      simp only [star_add, star_mul', hhalf_star]; ring
    rw [hexp, map_add, map_add, map_add, hre_sq, hre_half, hre_half, hre_half, hre_half,
      hre_sq, hre_symm]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  change _ = _ + ‖v 4‖ ^ 2 + _
  norm_num; ring

private lemma ripWitnessMatrix_isRIP_one {𝕜 : Type*} [RCLike 𝕜] :
    Matrix.IsRCLikeRestrictedIsometry (ripWitnessMatrix 𝕜) 1 0 := by
  rw [Matrix.isRCLikeRestrictedIsometry_iff]; refine ⟨le_rfl, fun v hv ↦ ?_⟩
  rw [Matrix.isRCLikeSparseVec_iff] at hv; obtain ⟨S, hScard, hSsupp⟩ := hv
  have hcross : ∑ i : Fin 4, RCLike.re (star (v i.castSucc) * v 4) = 0 := by
    by_cases hv4 : v 4 = 0
    · simp [hv4]
    · have h4mem : (4 : Fin 5) ∈ S := by by_contra hnot; exact hv4 (hSsupp 4 hnot)
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi_not : i.castSucc ∉ S := fun himem ↦ by
        have hsub : ({i.castSucc, (4 : Fin 5)} : Finset (Fin 5)) ⊆ S := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair (castSucc_ne_four i)] at h2; omega
      rw [hSsupp _ hi_not]; simp
  rw [ripWitnessMatrix_norm_sq, hcross, add_zero]; constructor <;> linarith

private lemma ripWitnessMatrix_isRIP_two {𝕜 : Type*} [RCLike 𝕜] :
    Matrix.IsRCLikeRestrictedIsometry (ripWitnessMatrix 𝕜) 2 (1 / 2) := by
  rw [Matrix.isRCLikeRestrictedIsometry_iff]; refine ⟨by norm_num, fun v hv ↦ ?_⟩
  rw [Matrix.isRCLikeSparseVec_iff] at hv; obtain ⟨S, hScard, hSsupp⟩ := hv
  have hcross_le : |∑ i : Fin 4, RCLike.re (star (v i.castSucc) * v 4)| ≤
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    by_cases hv4 : v 4 = 0
    · simp only [hv4, mul_zero, map_zero, Finset.sum_const_zero, abs_zero]; positivity
    · have h4mem : (4 : Fin 5) ∈ S := by by_contra hnot; exact hv4 (hSsupp 4 hnot)
      have herase : (S.erase 4).card ≤ 1 := by have := Finset.card_erase_of_mem h4mem; omega
      by_cases hex : ∃ i : Fin 4, i.castSucc ∈ S.erase 4
      · obtain ⟨i₀, hi₀⟩ := hex
        have hsum : ∑ i : Fin 4, RCLike.re (star (v i.castSucc) * v 4) =
            RCLike.re (star (v i₀.castSucc) * v 4) := by
          refine Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
          have hi_not : i.castSucc ∉ S := fun himem ↦ by
            have hi_er := Finset.mem_erase.mpr ⟨castSucc_ne_four i, himem⟩
            have hsub : ({i.castSucc, i₀.castSucc} : Finset (Fin 5)) ⊆ S.erase 4 := fun x hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_pair (Fin.castSucc_injective 4 |>.ne hne)] at h2; omega
          rw [hSsupp _ hi_not]; simp
        rw [hsum]
        have habs : |RCLike.re (star (v i₀.castSucc) * v 4)| ≤ ‖v i₀.castSucc‖ * ‖v 4‖ :=
          (RCLike.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
        have hamgm : ‖v i₀.castSucc‖ * ‖v 4‖ ≤
            (1 / 2 : ℝ) * (‖v i₀.castSucc‖ ^ 2 + ‖v 4‖ ^ 2) := by
          nlinarith [sq_nonneg (‖v i₀.castSucc‖ - ‖v 4‖)]
        have hsum_le : ‖v i₀.castSucc‖ ^ 2 + ‖v 4‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
          rw [ripWitness_toLp2_sq, ← Finset.sum_pair (f := fun j ↦ ‖v j‖ ^ 2) (castSucc_ne_four i₀)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            sq_nonneg _
        linarith
      · push Not at hex
        have hsum : ∑ i : Fin 4, RCLike.re (star (v i.castSucc) * v 4) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hi_not : i.castSucc ∉ S := fun himem ↦
            hex i (Finset.mem_erase.mpr ⟨castSucc_ne_four i, himem⟩)
          rw [hSsupp _ hi_not]; simp
        rw [hsum, abs_zero]; positivity
  rw [ripWitnessMatrix_norm_sq]; have hle := abs_le.mp hcross_le; constructor <;> linarith

private lemma ripWitness_gram_eq_one {S : Finset (Fin 5)} (hS : ∀ j ∈ S, j.1 < 4) :
    gramSubmatrix (ripWitnessMatrix ℂ) S = 1 := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  have ha4 : a.1 < 4 := hS a ha; have hb4 : b.1 < 4 := hS b hb
  rw [gramSubmatrix_def, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  simp only [Matrix.conjTranspose_apply, colSubmatrix_entry]
  fin_cases a <;> fin_cases b <;> simp_all [ripWitnessMatrix_def]

private lemma ripWitness_maxOffSupportERC_eq_half :
    maxOffSupportERC (ripWitnessMatrix ℂ) ({0} : Finset (Fin 5)) ({1} : Finset (Fin 5)) =
      1 / 2 := by
  set A := ripWitnessMatrix ℂ
  set T : Finset (Fin 5) := {0}; set Δ : Finset (Fin 5) := {1}
  have hgramT : gramSubmatrix A T = 1 := ripWitness_gram_eq_one fun j hj ↦ by
    fin_cases j <;> revert hj <;> decide
  have hinvT : (1 : Matrix T T ℂ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  have hproj : ∀ v : Fin 4 → ℂ, ∀ i : Fin 4,
      (projComplMatrix A T *ᵥ v) i = if i = 0 then 0 else v i := by
    intro v i
    rw [projComplMatrix_def, hgramT, hinvT, Matrix.mul_one, Matrix.sub_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec]
    have h0 : (colSubmatrix A T *ᵥ ((colSubmatrix A T)ᴴ *ᵥ v)) i = if i = 0 then v 0 else 0 := by
      have h0mem : (0 : Fin 5) ∈ T := Finset.mem_singleton_self 0
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, h0mem⟩]
      · simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, colSubmatrix_entry,
          Fin.sum_univ_four]
        fin_cases i <;> simp [A, ripWitnessMatrix_def]
      · rintro ⟨k, hk⟩ _ hne; exact (hne (Subtype.ext (Finset.mem_singleton.mp hk))).elim
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [h0]; fin_cases i <;> simp
  have hschur : schurComplMatrix A T Δ = 1 := by
    rw [schurComplMatrix_def, Matrix.mul_assoc]; ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha1 := Finset.mem_singleton.mp ha; have hb1 := Finset.mem_singleton.mp hb
    subst ha1; subst hb1
    have hmul : ∀ i : Fin 4,
        (projComplMatrix A T * colSubmatrix A Δ) i ⟨1, hb⟩ = if i = 1 then 1 else 0 := by
      intro i
      have hcol : (projComplMatrix A T * colSubmatrix A Δ) i ⟨1, hb⟩ =
          (projComplMatrix A T *ᵥ colVec A 1) i := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, colSubmatrix_entry, colVec_apply]
      rw [hcol, hproj (colVec A 1) i, colVec_apply]
      fin_cases i <;> simp [A, ripWitnessMatrix_def]
    simp only [Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      colSubmatrix_entry, Fin.sum_univ_four, hmul]
    simp [A, ripWitnessMatrix_def]
  have hinvS : (1 : Matrix Δ Δ ℂ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  have hA01 : A 0 1 = 0 := by simp [A, ripWitnessMatrix_def]
  have hA11 : A 1 1 = 1 := by simp [A, ripWitnessMatrix_def]
  have hA21 : A 2 1 = 0 := by simp [A, ripWitnessMatrix_def]
  have hA31 : A 3 1 = 0 := by simp [A, ripWitnessMatrix_def]
  have herc_val : ∀ ω : Fin 5, ‖WithLp.toLp 1 (offSupportERCVec A T Δ ω)‖ = ‖A 1 ω‖ := by
    intro ω; rw [PiLp.norm_eq_of_L1]
    have h1mem : (1 : Fin 5) ∈ Δ := Finset.mem_singleton_self 1
    rw [Finset.sum_eq_single ⟨1, h1mem⟩]
    · change ‖offSupportERCVec A T Δ ω ⟨1, h1mem⟩‖ = ‖A 1 ω‖
      rw [offSupportERCVec_def, hschur, hinvS, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      have hval : ((colSubmatrix A Δ)ᴴ *ᵥ (projComplMatrix A T *ᵥ colVec A ω)) ⟨1, h1mem⟩ =
          A 1 ω := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        simp only [Matrix.conjTranspose_apply, colSubmatrix_entry, hproj (colVec A ω),
          colVec_apply]
        rw [hA01, hA11, hA21, hA31]
        simp
      rw [hval]
    · rintro ⟨k, hk⟩ _ hne; exact (hne (Subtype.ext (Finset.mem_singleton.mp hk))).elim
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  refine le_antisymm ?_ ?_
  · rw [maxOffSupportERC_le_iff (by norm_num)]; intro ω hω; rw [herc_val ω]
    have hne : ω ≠ 0 ∧ ω ≠ 1 := by
      simp only [T, Δ, Finset.mem_union, Finset.mem_singleton, not_or] at hω; exact hω
    fin_cases ω
    · exact (hne.1 rfl).elim
    · exact (hne.2 rfl).elim
    · simp [A, ripWitnessMatrix_def]
    · simp [A, ripWitnessMatrix_def]
    · simp [A, ripWitnessMatrix_def]
  · have hle :=
      norm_toLp1_offSupportERCVec_le_maxOffSupportERC A T Δ (by decide : (4 : Fin 5) ∉ T ∪ Δ)
    rw [herc_val 4] at hle
    have hA14 : ‖A 1 4‖ = (1 / 2 : ℝ) := by simp [A, ripWitnessMatrix_def]
    linarith

private lemma ripWitness_residual_eq_noise :
    let A := ripWitnessMatrix ℂ
    let Ne : Finset (Fin 5) := ({0} : Finset (Fin 5)) ∪ ({1} : Finset (Fin 5))
    let y := noisyMeasurement A ripWitnessSignal ripWitnessNoise
    y - colSubmatrix A Ne *ᵥ genieLSOn A Ne y = ripWitnessNoise := by
  dsimp only
  set A := ripWitnessMatrix ℂ
  set Ne : Finset (Fin 5) := ({0} : Finset (Fin 5)) ∪ ({1} : Finset (Fin 5))
  set y := noisyMeasurement A ripWitnessSignal ripWitnessNoise
  have hgram : gramSubmatrix A Ne = 1 := ripWitness_gram_eq_one fun j hj ↦ by
    fin_cases j <;> revert hj <;> decide
  have hinvNe : (1 : Matrix Ne Ne ℂ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  have hy_val : ∀ i : Fin 4, y i =
      if i = 1 then (2 : ℂ) + Complex.I else if i = 2 then (1 / 10 : ℂ) * Complex.I else 0 := by
    intro i; dsimp only [y]; rw [noisyMeasurement_apply, ripWitnessMatrix_mulVec_apply]
    fin_cases i <;> simp [ripWitnessSignal_def, ripWitnessNoise_def]
  ext i
  rw [Pi.sub_apply, genieLSOn_def, hgram, hinvNe, Matrix.one_mulVec]
  have hproj : (colSubmatrix A Ne *ᵥ ((colSubmatrix A Ne)ᴴ *ᵥ y)) i =
      if i = 1 then (2 : ℂ) + Complex.I else 0 := by
    have hne : (⟨0, by decide⟩ : Ne) ≠ ⟨1, by decide⟩ := by decide
    have huniv : (Finset.univ : Finset Ne) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    simp only [Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hne,
      Matrix.conjTranspose_apply, colSubmatrix_entry, Fin.sum_univ_four]
    fin_cases i <;> simp [hy_val, A, ripWitnessMatrix_def]
  rw [hy_val i, hproj]; fin_cases i <;> simp [ripWitnessNoise_def]

private lemma ripWitness_corr_norm_eq :
    ‖(ripWitnessMatrix ℂ)ᴴ *ᵥ ripWitnessNoise‖ = 1 / 10 := by
  have hentry : ∀ j : Fin 5,
      ((ripWitnessMatrix ℂ)ᴴ *ᵥ ripWitnessNoise) j =
        if j = 2 then (1 / 10 : ℂ) * Complex.I
        else if j = 4 then (1 / 20 : ℂ) * Complex.I else 0 := by
    intro j; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Matrix.conjTranspose_apply]
    fin_cases j <;> simp [ripWitnessMatrix_def, ripWitnessNoise_def]; ring
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j; rw [hentry j]; fin_cases j <;> norm_num
  · have h2 := norm_le_pi_norm ((ripWitnessMatrix ℂ)ᴴ *ᵥ ripWitnessNoise) 2
    rw [hentry 2] at h2; simpa using h2

/-- **Complex RIP+ROC Intended-Domain Joint Non-Vacuity Theorem**: the concrete underdetermined
$4 \times 5$ unit-column-norm complex sensing system (`ripWitnessMatrix ℂ`, $T = \{0\}$,
$\Delta = \{1\}$, $\Delta_e = \{0\}$, genuinely non-real signal `ripWitnessSignal` and noise
`ripWitnessNoise`, $\gamma = 1$) jointly satisfies non-degeneracy, full RIP and
restricted-orthogonality hypotheses ($\delta_{|T|} = \delta_{|\Delta|} = 0$, $\delta_{|N_e|} =
1/2 < 1$, $\theta_{|T|,|\Delta|} = 1/2$, Schur denominator $3/4 > 0$), nonzero off-support ERC
($1/2$) and residual correlation ($1/10$), and all conclusions of `theorem1_modBpdn_recovery` and
`theorem1_part2_l2_rip_bound` simultaneously. -/
theorem theorem1_rip_intended_domain_nonvacuous :
    let A := ripWitnessMatrix ℂ
    let T : Finset (Fin 5) := {0}
    let Δ : Finset (Fin 5) := {1}
    let Δe : Finset (Fin 5) := {0}
    let x := ripWitnessSignal
    let w := ripWitnessNoise
    let γ : ℝ := 1
    let y := noisyMeasurement A x w
    let bTilde := restrictedModBpdnMin A T (T ∪ Δ) γ y
    Fintype.card (Fin 4) < Fintype.card (Fin 5) ∧
      T.Nonempty ∧ Δ.Nonempty ∧ Δe.Nonempty ∧
      (trueSupport T Δ Δe).Nonempty ∧ (T ∪ Δ)ᶜ.Nonempty ∧
      x ≠ 0 ∧ (x 1).im ≠ 0 ∧ w ≠ 0 ∧ (w 2).im ≠ 0 ∧
      IsValidSupportSplit T Δ Δe ∧
      (∀ j ∉ trueSupport T Δ Δe, x j = 0) ∧
      Matrix.IsRCLikeRestrictedIsometry A T.card 0 ∧
      Matrix.IsRCLikeRestrictedIsometry A Δ.card 0 ∧
      Matrix.IsRCLikeRestrictedIsometry A (T ∪ Δ).card (1 / 2) ∧
      Matrix.IsRCLikeRestrictedOrthogonal A T.card Δ.card (1 / 2) ∧
      (0 : ℝ) < 1 - 0 - (1 / 2 : ℝ) ^ 2 / (1 - 0) ∧
      maxOffSupportERC A T Δ = 1 / 2 ∧
      ‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ = 1 / 10 ∧
      ‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ <
        γ * (1 - maxOffSupportERC A T Δ) ∧
      IsUniqueModBpdnGlobalMin A T γ y bTilde ∧
      (∀ j ∉ T ∪ Δ, bTilde j = 0) ∧
      ‖bTilde - x‖ ≤
        γ * modBpdnLInfFactor A T Δ +
          ‖(gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ‖ * ‖w‖ ∧
      ‖WithLp.toLp 2 (bTilde - x)‖ ≤
        Matrix.l2OpNorm ((gramSubmatrix A (T ∪ Δ))⁻¹ * (colSubmatrix A (T ∪ Δ))ᴴ) *
          ‖WithLp.toLp 2 w‖ +
        γ * Real.sqrt Δ.card * modBpdnL2MatrixFactor A T Δ ∧
      ‖WithLp.toLp 2 (bTilde - x)‖ ≤
        γ * Real.sqrt Δ.card *
          Real.sqrt ((1 / 2 : ℝ) ^ 2 / (1 - 0) ^ 2 + 1) *
          (1 / (1 - 0 - (1 / 2 : ℝ) ^ 2 / (1 - 0))) +
        ‖WithLp.toLp 2 w‖ / Real.sqrt (1 - 1 / 2) := by
  dsimp only
  set A := ripWitnessMatrix ℂ
  set T : Finset (Fin 5) := {0}; set Δ : Finset (Fin 5) := {1}; set Δe : Finset (Fin 5) := {0}
  set x := ripWitnessSignal; set w := ripWitnessNoise; set y := noisyMeasurement A x w
  have hxim : (x 1).im ≠ 0 := by simp [x, ripWitnessSignal_def]
  have hwim : (w 2).im ≠ 0 := by simp [w, ripWitnessNoise_def]
  have hsplit : IsValidSupportSplit T Δ Δe := by rw [isValidSupportSplit_iff]; decide
  have hx_supp : ∀ j ∉ trueSupport T Δ Δe, x j = 0 := fun j hj ↦ by
    rw [trueSupport_def] at hj
    fin_cases j
    · simp [x, ripWitnessSignal_def]
    · exfalso; revert hj; decide
    · simp [x, ripWitnessSignal_def]
    · simp [x, ripWitnessSignal_def]
    · simp [x, ripWitnessSignal_def]
  have hAT : Matrix.IsRCLikeRestrictedIsometry A T.card 0 := ripWitnessMatrix_isRIP_one
  have hAΔ : Matrix.IsRCLikeRestrictedIsometry A Δ.card 0 := ripWitnessMatrix_isRIP_one
  have hANe : Matrix.IsRCLikeRestrictedIsometry A (T ∪ Δ).card (1 / 2) :=
    ripWitnessMatrix_isRIP_two
  have hθ : Matrix.IsRCLikeRestrictedOrthogonal A T.card Δ.card (1 / 2) :=
    Matrix.isRCLikeRestrictedOrthogonal_of_isRCLikeRestrictedIsometry ripWitnessMatrix_isRIP_two
  have hdenom : (0 : ℝ) < 1 - 0 - (1 / 2 : ℝ) ^ 2 / (1 - 0) := by norm_num
  have hfull : HasFullColRank A (T ∪ Δ) := hasFullColRank_of_rip hANe (by norm_num)
  have herc : maxOffSupportERC A T Δ = 1 / 2 := ripWitness_maxOffSupportERC_eq_half
  have hcorr : ‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ = 1 / 10 := by
    rw [ripWitness_residual_eq_noise, ripWitness_corr_norm_eq]
  have hcond :
      ‖Aᴴ *ᵥ (y - colSubmatrix A (T ∪ Δ) *ᵥ genieLSOn A (T ∪ Δ) y)‖ <
        (1 : ℝ) * (1 - maxOffSupportERC A T Δ) := by rw [hcorr, herc]; norm_num
  have hthm1 := theorem1_modBpdn_recovery hsplit hfull zero_le_one hx_supp w hcond
  have hx_ext : ∀ j ∉ T ∪ Δ, x j = 0 := fun j hj ↦
    hx_supp j fun hjN ↦ hj (extendedSupport_def T Δ ▸ trueSupport_subset_extendedSupport T Δ Δe hjN)
  have hglob : IsModBpdnGlobalMin A T 1 y (restrictedModBpdnMin A T (T ∪ Δ) 1 y) :=
    (isUniqueModBpdnGlobalMin_def A T 1 y _ ▸ hthm1.1).1
  have hrip_bound := theorem1_part2_l2_rip_bound (isValidSupportSplit_iff.mp hsplit).1
    hAT hAΔ hANe hθ (by norm_num) (by norm_num) hdenom zero_le_one hx_ext w hcond hglob
  exact ⟨by decide, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩,
    ⟨1, by rw [trueSupport_def]; decide⟩, ⟨4, by decide⟩, fun h ↦ hxim (by simp [h]), hxim,
    fun h ↦ hwim (by simp [h]), hwim, hsplit, hx_supp, hAT, hAΔ, hANe, hθ, hdenom, herc, hcorr,
    hcond, hthm1.1, hthm1.2.1, hthm1.2.2.1, hthm1.2.2.2, hrip_bound⟩

end NonVacuityWitness

end Papers.arxiv_0910_1623
