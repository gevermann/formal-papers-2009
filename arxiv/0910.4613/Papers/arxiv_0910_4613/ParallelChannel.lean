module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoheng Liu, Yingbin Liang, H. Vincent
   Poor, "Fading Cognitive Multiple-Access Channels With Confidential Messages", arXiv:0910.4613
   (v1), https://arxiv.org/abs/0910.4613. Original paper copyright (c) 2009 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section II.A–II.B & Appendix A: Parallel CMAC-CM Secrecy Capacity Region (Theorem 1)

Formalizes Section II.A–II.B and Appendix A of Ruoheng Liu, Yingbin Liang, and H. Vincent Poor,
*"Fading Cognitive Multiple-Access Channels With Confidential Messages"* (`arXiv:0910.4613v1`):

1. **Discrete Memoryless Parallel CMAC-CM Model (Section II.A, Eqs. 1–2)**:
   `parallelCMACChannel`, `parallelCMACChannel_apply`, `map_eval_parallelCMACChannel`,
   `secrecyLeakageRate`, `shannonEntropyRVReal_le_of_secrecyLeakageRate_le`.
2. **Single-Letter Subchannel Joint Law & Theorem 1 (Section II.B, Eq. 3 & Appendix A Eq. 39)**:
   `subchannelJointPMF`, `subchannelJointPMF_apply`, `subchannelJointMeasure`,
   `rvQ`, `rvU`, `rvX₁`, `rvX₂`, `rvY`, `rvY₂`, `subchannelSecrecyRate`, `subchannelCommonRate`,
   `subchannelSumRate`, `parallelSecrecyCapacityRegion` (**Theorem 1**), and
   `parallelSecrecyCapacityRegionDetQ_eq` (deterministic $Q_j = f_j(U_j)$ remark).
3. **Appendix A Achievability Proof (Eqs. 38–41)**:
   `liangPoorParallelRegion` (Eq. 40), `subchannelSecrecyRate_add_subchannelCommonRate` (Eq. 41),
   and `parallelSecrecyCapacityRegion_subset_liangPoorParallelRegion`.
4. **Appendix A Converse Proof (Eqs. 42–55)**:
   `converse_secrecy_fano_step` (Eqs. 42–45), `csiszar_sum_identity_1d` and `csiszar_sum_identity`
   (Csiszár–Körner 1978, Lemma 7; Eqs. 46–50), `converse_secrecy_rate_bound` (Eq. 50),
   `converse_common_rate_step` (Eqs. 51–53), and `converse_time_sharing_bound` (Eqs. 54–55).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0910_4613

/-! ### Mutual-Factorization Conditioning Calculus -/

section ConditioningCalculus

variable {Ω X Y Z₁ Z₂ : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
  [Fintype Z₁] [Fintype Z₂] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z₁] [MeasurableSingletonClass Z₁]
  [MeasurableSpace Z₂] [MeasurableSingletonClass Z₂]

/-- Conditioning random variables that factor through each other have equal conditional entropy. -/
theorem condEntropyRVReal_eq_of_mutual_comp {U : Ω → X} {V₁ : Ω → Z₁} {V₂ : Ω → Z₂}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV₁ : AEMeasurable V₁ P)
    (hV₂ : AEMeasurable V₂ P) (f₁ : Z₁ → Z₂) (f₂ : Z₂ → Z₁)
    (h12 : ∀ ω, f₁ (V₁ ω) = V₂ ω) (h21 : ∀ ω, f₂ (V₂ ω) = V₁ ω) :
    condEntropyRVReal U V₁ P = condEntropyRVReal U V₂ P := by
  refine le_antisymm ?_ ?_
  · rw [show V₂ = f₁ ∘ V₁ from (funext h12).symm]
    exact condEntropyRVReal_le_comp_right hU hV₁ Measurable.of_discrete
  · rw [show V₁ = f₂ ∘ V₂ from (funext h21).symm]
    exact condEntropyRVReal_le_comp_right hU hV₂ Measurable.of_discrete

/-- Conditioning random variables that factor through each other induce equal conditional mutual
informations. -/
theorem condMutualInfoRVReal_eq_of_mutual_comp {U : Ω → X} {Y_rv : Ω → Y}
    {V₁ : Ω → Z₁} {V₂ : Ω → Z₂} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hY : AEMeasurable Y_rv P) (hV₁ : AEMeasurable V₁ P) (hV₂ : AEMeasurable V₂ P)
    (f₁ : Z₁ → Z₂) (f₂ : Z₂ → Z₁) (h12 : ∀ ω, f₁ (V₁ ω) = V₂ ω) (h21 : ∀ ω, f₂ (V₂ ω) = V₁ ω) :
    condMutualInfoRVReal U Y_rv V₁ P = condMutualInfoRVReal U Y_rv V₂ P := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def,
    condEntropyRVReal_eq_of_mutual_comp hU hV₁ hV₂ f₁ f₂ h12 h21,
    condEntropyRVReal_eq_of_mutual_comp hY hV₁ hV₂ f₁ f₂ h12 h21,
    condEntropyRVReal_eq_of_mutual_comp (hU.prodMk hY) hV₁ hV₂ f₁ f₂ h12 h21]

/-- Random variables that factor through each other via measurable maps have identical mutual
information with any random variable `Y_rv`. -/
theorem mutualInfoRV_eq_of_mutual_comp {α β₁ β₂ : Type*}
    [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂] {Y_rv : Ω → α} {V₁ : Ω → β₁}
    {V₂ : Ω → β₂} {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y_rv P)
    (hV₁ : AEMeasurable V₁ P) (hV₂ : AEMeasurable V₂ P) (f₁ : β₁ → β₂) (f₂ : β₂ → β₁)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h12 : ∀ ω, f₁ (V₁ ω) = V₂ ω) (h21 : ∀ ω, f₂ (V₂ ω) = V₁ ω) :
    mutualInfoRV V₁ Y_rv P = mutualInfoRV V₂ Y_rv P := by
  refine le_antisymm ?_ ?_
  · rw [show V₁ = f₂ ∘ V₂ from (funext h21).symm, show Y_rv = id ∘ Y_rv from rfl]
    exact mutualInfoRV_comp_le hV₂ hY hf₂ measurable_id
  · rw [show V₂ = f₁ ∘ V₁ from (funext h12).symm, show Y_rv = id ∘ Y_rv from rfl]
    exact mutualInfoRV_comp_le hV₁ hY hf₁ measurable_id

/-- **Chain rule for conditional mutual information**:
$I(W_1; U, V \mid C) = I(W_1; V \mid C) + I(W_1; U \mid V, C)$. -/
theorem condMutualInfoRVReal_prod_right {U : Ω → X} {Y_rv : Ω → Y} {V : Ω → Z₁} {C : Ω → Z₂}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hY : AEMeasurable Y_rv P)
    (hV : AEMeasurable V P) (hC : AEMeasurable C P) :
    condMutualInfoRVReal U (fun ω ↦ (Y_rv ω, V ω)) C P =
      condMutualInfoRVReal U V C P + condMutualInfoRVReal U Y_rv (fun ω ↦ (V ω, C ω)) P := by
  rw [condMutualInfoRVReal_eq_cond_sub hU (hY.prodMk hV) hC,
    condMutualInfoRVReal_eq_cond_sub hU hV hC,
    condMutualInfoRVReal_eq_cond_sub hU hY (hV.prodMk hC)]
  have h1 := condEntropyRVReal_eq_of_mutual_comp hU ((hY.prodMk hV).prodMk hC)
    (hY.prodMk (hV.prodMk hC)) MeasurableEquiv.prodAssoc MeasurableEquiv.prodAssoc.symm
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  linarith

/-- Pairing $U$ with a component $Q$ of the conditioning pair $(X_2, Q)$ preserves conditional
mutual information: $I((Q, U); Y \mid X_2, Q) = I(U; Y \mid X_2, Q)$. -/
theorem condMutualInfoRVReal_prod_self_left {Q : Type*} [Fintype Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] {q : Ω → Q} {u : Ω → X} {y : Ω → Y} {x₂ : Ω → Z₁}
    {P : Measure Ω} [IsProbabilityMeasure P] (hq : AEMeasurable q P) (hu : AEMeasurable u P)
    (hy : AEMeasurable y P) (hx₂ : AEMeasurable x₂ P) :
    condMutualInfoRVReal (fun ω ↦ (q ω, u ω)) y (fun ω ↦ (x₂ ω, q ω)) P =
      condMutualInfoRVReal u y (fun ω ↦ (x₂ ω, q ω)) P := by
  rw [condMutualInfoRVReal_comm (hq.prodMk hu) hy (hx₂.prodMk hq),
    condMutualInfoRVReal_comm hu hy (hx₂.prodMk hq),
    condMutualInfoRVReal_eq_cond_sub hy (hq.prodMk hu) (hx₂.prodMk hq),
    condMutualInfoRVReal_eq_cond_sub hy hu (hx₂.prodMk hq),
    condEntropyRVReal_eq_of_mutual_comp hy ((hq.prodMk hu).prodMk (hx₂.prodMk hq))
      (hu.prodMk (hx₂.prodMk hq)) (fun z ↦ (z.1.2, z.2)) (fun z ↦ ((z.2.2, z.1), z.2))
      (fun _ ↦ rfl) (fun _ ↦ rfl)]

end ConditioningCalculus

/-! ### Section II.A: Discrete Memoryless Parallel CMAC-CM Model (Eqs. 1–2) -/

section ParallelModel

variable {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type*}

/-- The $L$-subchannel discrete memoryless parallel CMAC-CM transition kernel (Eq. 1):
$p(y_{[1,L]}, y_{2,[1,L]} \mid x_{1,[1,L]}, x_{2,[1,L]}) =
\prod_{j=1}^L p(y_j, y_{2,j} \mid x_{1,j}, x_{2,j})$. -/
def parallelCMACChannel (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    ((∀ j, X₁ j) × (∀ j, X₂ j)) → PMF (∀ j, Y j × Y₂ j) :=
  fun x ↦ PMF.pi fun j ↦ W j (x.1 j, x.2 j)

/-- Definitional unfolding of `parallelCMACChannel`. -/
lemma parallelCMACChannel_def (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    parallelCMACChannel W = fun x ↦ PMF.pi fun j ↦ W j (x.1 j, x.2 j) := rfl

/-- Pointwise evaluation of `parallelCMACChannel` as the product of subchannel kernels (Eq. 1). -/
@[simp, grind =]
theorem parallelCMACChannel_apply (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j)))
    (x₁ : ∀ j, X₁ j) (x₂ : ∀ j, X₂ j) (y : ∀ j, Y j × Y₂ j) :
    parallelCMACChannel W (x₁, x₂) y = ∏ j : Fin L, W j (x₁ j, x₂ j) (y j) := rfl

/-- Projecting the output of `parallelCMACChannel W (x₁, x₂)` onto subchannel `j` recovers
`W j (x₁ j, x₂ j)`. -/
@[simp]
theorem map_eval_parallelCMACChannel (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j)))
    (x₁ : ∀ j, X₁ j) (x₂ : ∀ j, X₂ j) (j : Fin L) :
    (parallelCMACChannel W (x₁, x₂)).map (Function.eval j) = W j (x₁ j, x₂ j) := by
  classical
  ext yj; rw [PMF.map_apply, parallelCMACChannel_def]
  let eqv : ((Y j × Y₂ j) × ∀ k : {k : Fin L // k ≠ j}, Y k.1 × Y₂ k.1) ≃
      ∀ k : Fin L, Y k × Y₂ k := (Equiv.piSplitAt j fun k ↦ Y k × Y₂ k).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hsplit : ∀ (z : Y j × Y₂ j) (g : ∀ k : {k : Fin L // k ≠ j}, Y k.1 × Y₂ k.1),
      (if yj = eqv (z, g) j then PMF.pi (fun k ↦ W k (x₁ k, x₂ k)) (eqv (z, g)) else 0) =
        (if yj = z then W j (x₁ j, x₂ j) z else 0) *
          PMF.pi (fun k : {k : Fin L // k ≠ j} ↦ W k.1 (x₁ k.1, x₂ k.1)) g := by
    intro z g; have hj : eqv (z, g) j = z := by simp [eqv]
    rw [hj]; split_ifs with h
    · rw [PMF.pi_apply, PMF.pi_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hj]
      congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase j)]
      let esub : ↥(Finset.univ.erase j) ≃ {k : Fin L // k ≠ j} :=
        ⟨fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩,
         fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← esub.symm.prod_comp]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [eqv, esub, k.2]
    · simp
  simp_rw [hsplit, ENNReal.tsum_mul_left,
    (PMF.pi fun k : {k : Fin L // k ≠ j} ↦ W k.1 (x₁ k.1, x₂ k.1)).tsum_coe, mul_one]
  rw [tsum_eq_single yj (fun z hz ↦ by simp [hz.symm])]; simp

/-- Block-normalized confidential leakage rate $\frac{1}{n} I(W_1; Y_2^n, X_2^n, W_0)$ (Eq. 2). -/
def secrecyLeakageRate {Ω α₀ α₁ β₂ γ₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₀] [MeasurableSpace α₁] [MeasurableSpace β₂] [MeasurableSpace γ₂]
    (n : ℕ) (W₀ : Ω → α₀) (W₁ : Ω → α₁) (X₂n : Ω → β₂) (Y₂n : Ω → γ₂) (P : Measure Ω) : ℝ :=
  (mutualInfoRV W₁ (fun ω ↦ (Y₂n ω, X₂n ω, W₀ ω)) P).toReal / (n : ℝ)

/-- Definitional unfolding of `secrecyLeakageRate`. -/
lemma secrecyLeakageRate_def {Ω α₀ α₁ β₂ γ₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₀] [MeasurableSpace α₁] [MeasurableSpace β₂] [MeasurableSpace γ₂]
    (n : ℕ) (W₀ : Ω → α₀) (W₁ : Ω → α₁) (X₂n : Ω → β₂) (Y₂n : Ω → γ₂) (P : Measure Ω) :
    secrecyLeakageRate n W₀ W₁ X₂n Y₂n P =
      (mutualInfoRV W₁ (fun ω ↦ (Y₂n ω, X₂n ω, W₀ ω)) P).toReal / (n : ℝ) := rfl

/-- Bridge from $\frac{1}{n} I(W_1; Y_2^n, X_2^n, W_0) \le \epsilon$ (Eq. 2) to
$H(W_1) \le H(W_1 \mid Y_2^n, X_2^n, W_0) + n \epsilon$ (Appendix A, Eq. (43)). -/
theorem shannonEntropyRVReal_le_of_secrecyLeakageRate_le
    {Ω α₀ α₁ β₂ γ₂ : Type*} [MeasurableSpace Ω] [Fintype α₀] [Fintype α₁] [Fintype β₂]
    [Fintype γ₂] [MeasurableSpace α₀] [MeasurableSingletonClass α₀]
    [MeasurableSpace α₁] [MeasurableSingletonClass α₁]
    [MeasurableSpace β₂] [MeasurableSingletonClass β₂]
    [MeasurableSpace γ₂] [MeasurableSingletonClass γ₂]
    {n : ℕ} (hn : 0 < n) {W₀ : Ω → α₀} {W₁ : Ω → α₁} {X₂n : Ω → β₂} {Y₂n : Ω → γ₂}
    {P : Measure Ω} [IsProbabilityMeasure P] (hW₀ : AEMeasurable W₀ P) (hW₁ : AEMeasurable W₁ P)
    (hX₂ : AEMeasurable X₂n P) (hY₂ : AEMeasurable Y₂n P)
    {ε : ℝ} (hsec : secrecyLeakageRate n W₀ W₁ X₂n Y₂n P ≤ ε) :
    shannonEntropyRVReal W₁ P ≤
      condEntropyRVReal W₁ (fun ω ↦ (Y₂n ω, X₂n ω, W₀ ω)) P + (n : ℝ) * ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [secrecyLeakageRate_def, div_le_iff₀ hn_pos,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hW₁ (hY₂.prodMk (hX₂.prodMk hW₀)),
    mul_comm] at hsec
  linarith

end ParallelModel

/-! ### Section II.B & Appendix A: Single-Letter Subchannel Joint Law & Theorem 1 -/

section SingleLetterRegion

variable {Q U X₁ X₂ Y Y₂ : Type*}

/-- The 6-tuple subchannel joint probability mass function (Appendix A, Eq. (39)):
$p(q_j, u_j, x_{1,j}, x_{2,j}, y_j, y_{2,j}) =
p(q_j, x_{2,j}) p(u_j \mid q_j) p(x_{1,j} \mid u_j) W_j(y_j, y_{2,j} \mid x_{1,j}, x_{2,j})$. -/
def subchannelJointPMF (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) : PMF (Q × U × X₁ × X₂ × Y × Y₂) :=
  pQX₂.bind fun qx₂ ↦ (pU qx₂.1).bind fun u ↦ (pX₁ u).bind fun x₁ ↦
    (W (x₁, qx₂.2)).map fun yy₂ ↦ (qx₂.1, u, x₁, qx₂.2, yy₂.1, yy₂.2)

/-- Definitional unfolding of `subchannelJointPMF`. -/
lemma subchannelJointPMF_def (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelJointPMF pQX₂ pU pX₁ W =
      pQX₂.bind fun qx₂ ↦ (pU qx₂.1).bind fun u ↦ (pX₁ u).bind fun x₁ ↦
        (W (x₁, qx₂.2)).map fun yy₂ ↦ (qx₂.1, u, x₁, qx₂.2, yy₂.1, yy₂.2) := rfl

/-- Explicit factored point-mass evaluation of `subchannelJointPMF` (Eq. 39). -/
@[simp, grind =]
theorem subchannelJointPMF_apply (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂)))
    (q : Q) (u : U) (x₁ : X₁) (x₂ : X₂) (y : Y) (y₂ : Y₂) :
    subchannelJointPMF pQX₂ pU pX₁ W (q, u, x₁, x₂, y, y₂) =
      pQX₂ (q, x₂) * pU q u * pX₁ u x₁ * W (x₁, x₂) (y, y₂) := by
  classical
  rw [subchannelJointPMF_def, PMF.bind_apply, tsum_eq_single (q, x₂)]
  · rw [PMF.bind_apply, tsum_eq_single u]
    · rw [PMF.bind_apply, tsum_eq_single x₁]
      · rw [PMF.map_apply, tsum_eq_single (y, y₂)]
        · simp [mul_assoc]
        · rintro ⟨y', y₂'⟩ hne
          simp [show ¬(y = y' ∧ y₂ = y₂') by rintro ⟨rfl, rfl⟩; exact hne rfl]
      · intro x₁' hx₁'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx₁'.symm], mul_zero]
    · intro u' hu'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hu'.symm], mul_zero], mul_zero]
  · rintro ⟨q', x₂'⟩ hne
    have hnot : ¬(q = q' ∧ x₂ = x₂') := by rintro ⟨rfl, rfl⟩; exact hne rfl
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
          simp only [Prod.mk.injEq, ite_eq_right_iff]; tauto, mul_zero], mul_zero], mul_zero]

/-- Replacing $U$ by $\tilde{U} = Q \times U$ pushes `subchannelJointPMF` forward along the graph
embedding $\omega \mapsto (\omega.1, (\omega.1, \omega.2.1), \omega.2.2)$. -/
theorem subchannelJointPMF_graphU (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelJointPMF pQX₂ (fun q ↦ (pU q).map (Prod.mk q)) (fun qu ↦ pX₁ qu.2) W =
      (subchannelJointPMF pQX₂ pU pX₁ W).map (fun ω ↦ (ω.1, (ω.1, ω.2.1), ω.2.2)) := by
  rw [subchannelJointPMF_def, subchannelJointPMF_def, PMF.map_bind]
  congr 1; funext qx₂; rw [PMF.bind_map, PMF.map_bind]
  congr 1; funext u; dsimp only [Function.comp_apply]; rw [PMF.map_bind]
  congr 1; funext x₁; rw [PMF.map_comp]; rfl

/-- Coordinate projection random variable $Q_j$ on the 6-tuple subchannel sample space. -/
def rvQ (ω : Q × U × X₁ × X₂ × Y × Y₂) : Q := ω.1
/-- Coordinate projection random variable $U_j$ on the 6-tuple subchannel sample space. -/
def rvU (ω : Q × U × X₁ × X₂ × Y × Y₂) : U := ω.2.1
/-- Coordinate projection random variable $X_{1,j}$ on the 6-tuple subchannel sample space. -/
def rvX₁ (ω : Q × U × X₁ × X₂ × Y × Y₂) : X₁ := ω.2.2.1
/-- Coordinate projection random variable $X_{2,j}$ on the 6-tuple subchannel sample space. -/
def rvX₂ (ω : Q × U × X₁ × X₂ × Y × Y₂) : X₂ := ω.2.2.2.1
/-- Coordinate projection random variable $Y_j$ on the 6-tuple subchannel sample space. -/
def rvY (ω : Q × U × X₁ × X₂ × Y × Y₂) : Y := ω.2.2.2.2.1
/-- Coordinate projection random variable $Y_{2,j}$ on the 6-tuple subchannel sample space. -/
def rvY₂ (ω : Q × U × X₁ × X₂ × Y × Y₂) : Y₂ := ω.2.2.2.2.2

variable [MeasurableSpace Q] [MeasurableSpace U] [MeasurableSpace X₁]
  [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]

/-- Probability measure on $Q \times U \times X_1 \times X_2 \times Y \times Y_2$ induced by
`subchannelJointPMF`. -/
def subchannelJointMeasure (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) : Measure (Q × U × X₁ × X₂ × Y × Y₂) :=
  (subchannelJointPMF pQX₂ pU pX₁ W).toMeasure

/-- Definitional unfolding of `subchannelJointMeasure`. -/
lemma subchannelJointMeasure_def (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelJointMeasure pQX₂ pU pX₁ W = (subchannelJointPMF pQX₂ pU pX₁ W).toMeasure := rfl

instance instIsProbabilityMeasureSubchannelJointMeasure
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    IsProbabilityMeasure (subchannelJointMeasure pQX₂ pU pX₁ W) :=
  PMF.toMeasure.isProbabilityMeasure _

@[fun_prop] theorem measurable_rvQ : Measurable (@rvQ Q U X₁ X₂ Y Y₂) := measurable_fst
@[fun_prop] theorem measurable_rvU : Measurable (@rvU Q U X₁ X₂ Y Y₂) :=
  measurable_fst.comp measurable_snd
@[fun_prop] theorem measurable_rvX₁ : Measurable (@rvX₁ Q U X₁ X₂ Y Y₂) :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)
@[fun_prop] theorem measurable_rvX₂ : Measurable (@rvX₂ Q U X₁ X₂ Y Y₂) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
@[fun_prop] theorem measurable_rvY : Measurable (@rvY Q U X₁ X₂ Y Y₂) :=
  measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
@[fun_prop] theorem measurable_rvY₂ : Measurable (@rvY₂ Q U X₁ X₂ Y Y₂) :=
  measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- Single-letter subchannel common-message rate term $I(Q_j, X_{2,j}; Y_j)$ (Eq. 3). -/
def subchannelCommonRate (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) : ℝ :=
  (mutualInfoRV (fun ω ↦ (rvQ ω, rvX₂ ω)) rvY (subchannelJointMeasure pQX₂ pU pX₁ W)).toReal

/-- Definitional unfolding of `subchannelCommonRate`. -/
lemma subchannelCommonRate_def (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelCommonRate pQX₂ pU pX₁ W =
      (mutualInfoRV (fun ω ↦ (rvQ ω, rvX₂ ω)) rvY
        (subchannelJointMeasure pQX₂ pU pX₁ W)).toReal := rfl

/-- Graph-lifting $U_j$ to $\tilde{U}_j = Q_j \times U_j$ preserves `subchannelCommonRate`. -/
theorem subchannelCommonRate_graphU (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelCommonRate pQX₂ (fun q ↦ (pU q).map (Prod.mk q)) (fun qu ↦ pX₁ qu.2) W =
      subchannelCommonRate pQX₂ pU pX₁ W := by
  let Φ : Q × U × X₁ × X₂ × Y × Y₂ → Q × (Q × U) × X₁ × X₂ × Y × Y₂ :=
    fun ω ↦ (ω.1, (ω.1, ω.2.1), ω.2.2)
  have hΦ : Measurable Φ := by fun_prop
  rw [subchannelCommonRate_def, subchannelCommonRate_def, subchannelJointMeasure_def,
    subchannelJointPMF_graphU, ← PMF.toMeasure_map _ _ hΦ, mutualInfoRV_def, mutualInfoRV_def,
    Measure.map_map (by fun_prop) hΦ]; rfl

variable [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Y₂]

/-- Single-letter subchannel sum-rate term
$I(U_j, X_{2,j}, Q_j; Y_j) - I(U_j; Y_{2,j} \mid X_{2,j}, Q_j)$ (Appendix A, Eq. (40)). -/
def subchannelSumRate (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) : ℝ :=
  let P := subchannelJointMeasure pQX₂ pU pX₁ W
  (mutualInfoRV (fun ω ↦ (rvU ω, rvX₂ ω, rvQ ω)) rvY P).toReal -
    condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) P

/-- Definitional unfolding of `subchannelSumRate`. -/
lemma subchannelSumRate_def (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelSumRate pQX₂ pU pX₁ W =
      (mutualInfoRV (fun ω ↦ (rvU ω, rvX₂ ω, rvQ ω)) rvY
        (subchannelJointMeasure pQX₂ pU pX₁ W)).toReal -
      condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω))
        (subchannelJointMeasure pQX₂ pU pX₁ W) := rfl

variable [Fintype Y]

/-- Single-letter subchannel confidential rate term
$I(U_j; Y_j \mid X_{2,j}, Q_j) - I(U_j; Y_{2,j} \mid X_{2,j}, Q_j)$ (Eq. 3). -/
def subchannelSecrecyRate (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) : ℝ :=
  let P := subchannelJointMeasure pQX₂ pU pX₁ W
  condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) P -
    condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) P

/-- Definitional unfolding of `subchannelSecrecyRate`. -/
lemma subchannelSecrecyRate_def (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelSecrecyRate pQX₂ pU pX₁ W =
      condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₂ ω, rvQ ω))
        (subchannelJointMeasure pQX₂ pU pX₁ W) -
      condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω))
        (subchannelJointMeasure pQX₂ pU pX₁ W) := rfl

variable [MeasurableSingletonClass Q] [MeasurableSingletonClass U]
  [MeasurableSingletonClass X₂] [MeasurableSingletonClass Y] [MeasurableSingletonClass Y₂]

/-- Graph-lifting $U_j$ to $\tilde{U}_j = Q_j \times U_j$ preserves `subchannelSecrecyRate`
(Theorem 1 remark, lines 283–284). -/
theorem subchannelSecrecyRate_graphU (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelSecrecyRate pQX₂ (fun q ↦ (pU q).map (Prod.mk q)) (fun qu ↦ pX₁ qu.2) W =
      subchannelSecrecyRate pQX₂ pU pX₁ W := by
  let P := subchannelJointMeasure pQX₂ pU pX₁ W
  let Φ : Q × U × X₁ × X₂ × Y × Y₂ → Q × (Q × U) × X₁ × X₂ × Y × Y₂ :=
    fun ω ↦ (ω.1, (ω.1, ω.2.1), ω.2.2)
  have hΦ : Measurable Φ := by fun_prop
  have hP : subchannelJointMeasure pQX₂ (fun q ↦ (pU q).map (Prod.mk q))
      (fun qu ↦ pX₁ qu.2) W = P.map Φ := by
    rw [subchannelJointMeasure_def, subchannelJointPMF_graphU, ← PMF.toMeasure_map _ _ hΦ]; rfl
  have hY : condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) (P.map Φ) =
      condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) P := by
    have h1 : condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) (P.map Φ) =
        condMutualInfoRVReal (fun ω ↦ (rvQ ω, rvU ω)) rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) P := by
      simp only [condMutualInfoRVReal_def, condEntropyRVReal_def]
      rw [Measure.map_map (by fun_prop) hΦ, Measure.map_map (by fun_prop) hΦ,
        Measure.map_map (by fun_prop) hΦ]; rfl
    rw [h1, condMutualInfoRVReal_prod_self_left (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)]
  have hY₂ : condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) (P.map Φ) =
      condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) P := by
    have h1 : condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) (P.map Φ) =
        condMutualInfoRVReal (fun ω ↦ (rvQ ω, rvU ω)) rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) P := by
      simp only [condMutualInfoRVReal_def, condEntropyRVReal_def]
      rw [Measure.map_map (by fun_prop) hΦ, Measure.map_map (by fun_prop) hΦ,
        Measure.map_map (by fun_prop) hΦ]; rfl
    rw [h1, condMutualInfoRVReal_prod_self_left (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)]
  rw [subchannelSecrecyRate_def, hP, subchannelSecrecyRate_def]
  exact congrArg₂ Sub.sub hY hY₂

universe u in
/-- The single-letter secrecy capacity region $\mathcal{C}_s^{[\mathrm{P}]}$ of the parallel
CMAC-CM (**Theorem 1**, Section II.B, Eq. (3)). -/
def parallelSecrecyCapacityRegion {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSpace (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSpace (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
    ∃ (Q U : Fin L → Type u) (_ : ∀ j, Fintype (Q j)) (_ : ∀ j, Fintype (U j))
      (_ : ∀ j, MeasurableSpace (Q j)) (_ : ∀ j, MeasurableSingletonClass (Q j))
      (_ : ∀ j, MeasurableSpace (U j)) (_ : ∀ j, MeasurableSingletonClass (U j))
      (pQX₂ : ∀ j, PMF (Q j × X₂ j)) (pU : ∀ j, Q j → PMF (U j)) (pX₁ : ∀ j, U j → PMF (X₁ j)),
      R.2 ≤ ∑ j : Fin L, subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j) ∧
      R.1 ≤ ∑ j : Fin L, subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j)}

universe u in
/-- The parallel CMAC-CM secrecy capacity region restricted to auxiliary distributions where
$Q_j = f_j(U_j)$ is a deterministic function of $U_j$ for every $j = 1, \dots, L$
(Theorem 1 remark, Section II.B, lines 283–284). -/
def parallelSecrecyCapacityRegionDetQ {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSpace (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSpace (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
    ∃ (Q U : Fin L → Type u) (_ : ∀ j, Fintype (Q j)) (_ : ∀ j, Fintype (U j))
      (_ : ∀ j, MeasurableSpace (Q j)) (_ : ∀ j, MeasurableSingletonClass (Q j))
      (_ : ∀ j, MeasurableSpace (U j)) (_ : ∀ j, MeasurableSingletonClass (U j))
      (pQX₂ : ∀ j, PMF (Q j × X₂ j)) (pU : ∀ j, Q j → PMF (U j))
      (pX₁ : ∀ j, U j → PMF (X₁ j)) (f : ∀ j, U j → Q j),
      (∀ j q u, u ∈ (pU j q).support → f j u = q) ∧
      R.2 ≤ ∑ j : Fin L, subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j) ∧
      R.1 ≤ ∑ j : Fin L, subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j)}

universe u in
/-- **Theorem 1 Deterministic-$Q_j$ Characterization** (Section II.B, lines 283–284): choosing
$Q_j = f_j(U_j)$ to be a deterministic function of $U_j$ for each $j = 1, \dots, L$ yields the
exact secrecy capacity region $\mathcal{C}_s^{[\mathrm{P}]}$. -/
theorem parallelSecrecyCapacityRegionDetQ_eq {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    parallelSecrecyCapacityRegionDetQ W = parallelSecrecyCapacityRegion W := by
  ext R
  refine ⟨fun ⟨hR₀, hR₁, Q, U, hFQ, hFU, hMQ, hSQ, hMU, hSU, pQX₂, pU, pX₁, _, _, h2, h1⟩ ↦
    ⟨hR₀, hR₁, Q, U, hFQ, hFU, hMQ, hSQ, hMU, hSU, pQX₂, pU, pX₁, h2, h1⟩, ?_⟩
  rintro ⟨hR₀, hR₁, Q, U, _, _, _, _, _, _, pQX₂, pU, pX₁, h2, h1⟩
  refine ⟨hR₀, hR₁, Q, fun j ↦ Q j × U j, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, pQX₂, fun j q ↦ (pU j q).map (Prod.mk q),
    fun j qu ↦ pX₁ j qu.2, fun _ ↦ Prod.fst, fun j q qu hqu ↦ ?_, ?_, ?_⟩
  · obtain ⟨u, _, hqu_eq⟩ := (PMF.mem_support_map_iff (Prod.mk q) (pU j q) qu).1 hqu
    exact (congrArg Prod.fst hqu_eq).symm
  · simpa only [subchannelSecrecyRate_graphU] using h2
  · simpa only [subchannelCommonRate_graphU] using h1

end SingleLetterRegion

/-! ### Appendix A: Achievability Proof (Eqs. 38–41) -/

section Achievability

universe u in
/-- The single-letter Liang–Poor parallel achievable region $\mathcal{R}_s^P$ obtained from
Liang–Poor (2008, Corollary 3) with independent subchannel components (Appendix A, Eq. (40)). -/
def liangPoorParallelRegion {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSpace (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSpace (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
    ∃ (Q U : Fin L → Type u) (_ : ∀ j, Fintype (Q j)) (_ : ∀ j, Fintype (U j))
      (_ : ∀ j, MeasurableSpace (Q j)) (_ : ∀ j, MeasurableSingletonClass (Q j))
      (_ : ∀ j, MeasurableSpace (U j)) (_ : ∀ j, MeasurableSingletonClass (U j))
      (pQX₂ : ∀ j, PMF (Q j × X₂ j)) (pU : ∀ j, Q j → PMF (U j)) (pX₁ : ∀ j, U j → PMF (X₁ j)),
      R.2 ≤ ∑ j : Fin L, subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j) ∧
      R.1 + R.2 ≤ ∑ j : Fin L, subchannelSumRate (pQX₂ j) (pU j) (pX₁ j) (W j)}

/-- **General chain-rule decomposition of mutual information**:
$I(U; Y \mid Z) + I(Z; Y) = I((U, Z); Y)$ for any finite random variables $U, Y, Z$. -/
theorem condMutualInfoRVReal_add_toReal_mutualInfoRV
    {Ω U Y Z : Type*} [MeasurableSpace Ω] [Fintype U] [Fintype Y] [Fintype Z]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {u : Ω → U} {y : Ω → Y} {z : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hu : AEMeasurable u P) (hy : AEMeasurable y P) (hz : AEMeasurable z P) :
    condMutualInfoRVReal u y z P + (mutualInfoRV z y P).toReal =
      (mutualInfoRV (fun ω ↦ (u ω, z ω)) y P).toReal := by
  rw [condMutualInfoRVReal_comm hu hy hz, condMutualInfoRVReal_eq_cond_sub hy hu hz,
    mutualInfoRV_comm hz hy, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hy hz,
    mutualInfoRV_comm (hu.prodMk hz) hy,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hy (hu.prodMk hz)]; ring

/-- **Appendix A Eq. (41) identity** (line 886):
$[I(U_j; Y_j \mid X_{2,j}, Q_j) - I(U_j; Y_{2,j} \mid X_{2,j}, Q_j)] + I(Q_j, X_{2,j}; Y_j) =
I(U_j, X_{2,j}, Q_j; Y_j) - I(U_j; Y_{2,j} \mid X_{2,j}, Q_j)$. -/
theorem subchannelSecrecyRate_add_subchannelCommonRate {Q U X₁ X₂ Y Y₂ : Type*}
    [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelSecrecyRate pQX₂ pU pX₁ W + subchannelCommonRate pQX₂ pU pX₁ W =
      subchannelSumRate pQX₂ pU pX₁ W := by
  let P := subchannelJointMeasure pQX₂ pU pX₁ W
  rw [subchannelSecrecyRate_def, subchannelCommonRate_def, subchannelSumRate_def]
  have hcomm : mutualInfoRV (fun ω ↦ (rvQ ω, rvX₂ ω)) rvY P =
      mutualInfoRV (fun ω ↦ (rvX₂ ω, rvQ ω)) rvY P :=
    mutualInfoRV_eq_of_mutual_comp (by fun_prop) (by fun_prop) (by fun_prop)
      Prod.swap Prod.swap measurable_swap measurable_swap (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hchain := condMutualInfoRVReal_add_toReal_mutualInfoRV (P := P)
    (u := rvU) (y := rvY) (z := fun ω ↦ (rvX₂ ω, rvQ ω))
    (by fun_prop) (by fun_prop) (by fun_prop)
  rw [hcomm]; linarith

universe u in
/-- **Appendix A Achievability Inclusion** (lines 889–891):
$\mathcal{C}_s^{[\mathrm{P}]} \subseteq \mathcal{R}_s^P$. -/
theorem parallelSecrecyCapacityRegion_subset_liangPoorParallelRegion
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    parallelSecrecyCapacityRegion W ⊆ liangPoorParallelRegion W := by
  rintro R ⟨hR₀, hR₁, Q, U, hFQ, hFU, hMQ, hSQ, hMU, hSU, pQX₂, pU, pX₁, h2, h1⟩
  refine ⟨hR₀, hR₁, Q, U, hFQ, hFU, hMQ, hSQ, hMU, hSU, pQX₂, pU, pX₁, h2, ?_⟩
  calc R.1 + R.2
      ≤ (∑ j : Fin L, subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j)) +
          ∑ j : Fin L, subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j) := add_le_add h1 h2
    _ = ∑ j : Fin L, (subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j) +
          subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j)) := by
        rw [add_comm, ← Finset.sum_add_distrib]
    _ = ∑ j : Fin L, subchannelSumRate (pQX₂ j) (pU j) (pX₁ j) (W j) :=
        Finset.sum_congr rfl fun j _ ↦
          subchannelSecrecyRate_add_subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j)

end Achievability

/-! ### Appendix A: Converse Proof (Eqs. 42–55) -/

section Converse

/-- **Appendix A Eqs. (42)–(45) Fano & Secrecy Step**: under $n R_1 \le H(W_1)$,
$H(W_0, W_1 \mid Y^n) \le n \delta$ (Eq. 42), and
$H(W_1) \le H(W_1 \mid Y_2^n, X_2^n, W_0) + n \epsilon$ (Eq. 43), one has
$H(W_1 \mid Y^n, X_2^n, W_0) \le n \delta$ and
$n R_1 \le I(W_1; Y^n \mid X_2^n, W_0) - I(W_1; Y_2^n \mid X_2^n, W_0) + n(\epsilon + \delta)$. -/
theorem converse_secrecy_fano_step
    {Ω α₀ α₁ β₂ γ γ₂ : Type*} [MeasurableSpace Ω]
    [Fintype α₀] [Fintype α₁] [Fintype β₂] [Fintype γ] [Fintype γ₂]
    [MeasurableSpace α₀] [MeasurableSingletonClass α₀]
    [MeasurableSpace α₁] [MeasurableSingletonClass α₁]
    [MeasurableSpace β₂] [MeasurableSingletonClass β₂]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace γ₂] [MeasurableSingletonClass γ₂]
    {n : ℕ} {R₁ ε δ : ℝ} {W₀ : Ω → α₀} {W₁ : Ω → α₁}
    {X₂n : Ω → β₂} {Yn : Ω → γ} {Y₂n : Ω → γ₂} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW₀ : AEMeasurable W₀ P) (hW₁ : AEMeasurable W₁ P) (hX₂ : AEMeasurable X₂n P)
    (hY : AEMeasurable Yn P) (hY₂ : AEMeasurable Y₂n P)
    (hR₁ : (n : ℝ) * R₁ ≤ shannonEntropyRVReal W₁ P)
    (hFano : condEntropyRVReal (fun ω ↦ (W₀ ω, W₁ ω)) Yn P ≤ (n : ℝ) * δ)
    (hSec : shannonEntropyRVReal W₁ P ≤
      condEntropyRVReal W₁ (fun ω ↦ (Y₂n ω, X₂n ω, W₀ ω)) P + (n : ℝ) * ε) :
    condEntropyRVReal W₁ (fun ω ↦ (Yn ω, X₂n ω, W₀ ω)) P ≤ (n : ℝ) * δ ∧
      (n : ℝ) * R₁ ≤ condMutualInfoRVReal W₁ Yn (fun ω ↦ (X₂n ω, W₀ ω)) P -
        condMutualInfoRVReal W₁ Y₂n (fun ω ↦ (X₂n ω, W₀ ω)) P + (n : ℝ) * (ε + δ) := by
  have h1 := condEntropyRVReal_eq_of_mutual_comp hW₁ (hY.prodMk (hX₂.prodMk hW₀))
    (hX₂.prodMk (hW₀.prodMk hY)) (fun z ↦ (z.2.1, (z.2.2, z.1)))
    (fun z ↦ (z.2.2, (z.1, z.2.1))) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h2 := condEntropyRVReal_prod_right_le hW₁ hX₂ (hW₀.prodMk hY)
  have h3 : condEntropyRVReal (fun ω ↦ (W₁ ω, W₀ ω)) Yn P =
      condEntropyRVReal (fun ω ↦ (W₀ ω, W₁ ω)) Yn P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (W₀ ω, W₁ ω)) Yn P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hW₀.prodMk hW₁) hY
  have h4 := condEntropyRVReal_prod_left hW₁ hW₀ hY
  have h5 : 0 ≤ condEntropyRVReal W₀ Yn P := condEntropyRVReal_nonneg W₀ Yn P
  refine ⟨by linarith, ?_⟩
  rw [condMutualInfoRVReal_eq_cond_sub hW₁ hY (hX₂.prodMk hW₀),
    condMutualInfoRVReal_eq_cond_sub hW₁ hY₂ (hX₂.prodMk hW₀)]; linarith

/-- Strict-prefix slice $A^{< m}(\omega) = (A_r(\omega))_{r.1 < m}$ of an indexed family. -/
def headTuple {Ω : Type*} {M : ℕ} {α : Fin M → Type*}
    (A : ∀ k : Fin M, Ω → α k) (m : ℕ) (ω : Ω) : ∀ r : {r : Fin M // r.val < m}, α r.1 :=
  fun r ↦ A r.1 ω

/-- Weak-suffix slice $B^{\ge m}(\omega) = (B_r(\omega))_{m \le r.1}$ of an indexed family. -/
def tailTuple {Ω : Type*} {M : ℕ} {β : Fin M → Type*}
    (B : ∀ k : Fin M, Ω → β k) (m : ℕ) (ω : Ω) : ∀ r : {r : Fin M // m ≤ r.val}, β r.1 :=
  fun r ↦ B r.1 ω

/-- Prefix random tuple $A_{< k} = (A_r)_{r < k}$ for $k \in \mathrm{Fin}\,M$. -/
abbrev prefixRV {Ω : Type*} {M : ℕ} {α : Fin M → Type*}
    (A : ∀ k : Fin M, Ω → α k) (k : Fin M) : Ω → ∀ r : {r : Fin M // r.val < k.val}, α r.1 :=
  headTuple A k.val

/-- Suffix random tuple $B_{> k} = (B_r)_{k < r}$ for $k \in \mathrm{Fin}\,M$. -/
abbrev suffixRV {Ω : Type*} {M : ℕ} {β : Fin M → Type*}
    (B : ∀ k : Fin M, Ω → β k) (k : Fin M) : Ω → ∀ r : {r : Fin M // k.val + 1 ≤ r.val}, β r.1 :=
  tailTuple B (k.val + 1)

private lemma aemeasurable_headTuple {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {α : Fin M → Type*} [∀ k, MeasurableSpace (α k)] {P : Measure Ω}
    {A : ∀ k : Fin M, Ω → α k} (hA : ∀ k, AEMeasurable (A k) P) (m : ℕ) :
    AEMeasurable (headTuple A m) P := AEMeasurable.of_eval fun r ↦ hA r.1

private lemma aemeasurable_tailTuple {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {β : Fin M → Type*} [∀ k, MeasurableSpace (β k)] {P : Measure Ω}
    {B : ∀ k : Fin M, Ω → β k} (hB : ∀ k, AEMeasurable (B k) P) (m : ℕ) :
    AEMeasurable (tailTuple B m) P := AEMeasurable.of_eval fun r ↦ hB r.1

private lemma finite_telescoping_sum (M : ℕ) (f : ℕ → ℝ) :
    (∑ k : Fin M, (f (k.val + 1) - f k.val)) = f M - f 0 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

private lemma cast_apply_eq {ι : Type*} {α : ι → Type*} {i j : ι} (h : i = j)
    (F : ∀ k, α k) : cast (congrArg α h.symm) (F j) = F i := by subst h; rfl

/-- **1D Csiszár Sum Identity** (Csiszár–Körner 1978, Lemma 7):
$I(W_1; A \mid C) - I(W_1; B \mid C) =
\sum_{k \in \mathrm{Fin}\,M} [I(W_1; A_k \mid (A_{< k}, B_{> k}), C) -
I(W_1; B_k \mid (A_{< k}, B_{> k}), C)]$. -/
theorem csiszar_sum_identity_1d
    {Ω W γ : Type*} [MeasurableSpace Ω] [Fintype W] [Fintype γ]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {M : ℕ} {α β : Fin M → Type*} [∀ k, Fintype (α k)] [∀ k, Fintype (β k)]
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    [∀ k, MeasurableSpace (β k)] [∀ k, MeasurableSingletonClass (β k)]
    {W₁ : Ω → W} {C : Ω → γ} {A : ∀ k : Fin M, Ω → α k} {B : ∀ k : Fin M, Ω → β k}
    {P : Measure Ω} [IsProbabilityMeasure P] (hW₁ : AEMeasurable W₁ P) (hC : AEMeasurable C P)
    (hA : ∀ k, AEMeasurable (A k) P) (hB : ∀ k, AEMeasurable (B k) P) :
    condMutualInfoRVReal W₁ (fun ω k ↦ A k ω) C P -
        condMutualInfoRVReal W₁ (fun ω k ↦ B k ω) C P =
      ∑ k : Fin M,
        (condMutualInfoRVReal W₁ (A k) (fun ω ↦ ((prefixRV A k ω, suffixRV B k ω), C ω)) P -
          condMutualInfoRVReal W₁ (B k) (fun ω ↦ ((prefixRV A k ω, suffixRV B k ω), C ω)) P) := by
  let Z (m : ℕ) (ω : Ω) := (headTuple A m ω, tailTuple B m ω)
  have hZ : ∀ m, AEMeasurable (Z m) P := fun m ↦
    (aemeasurable_headTuple hA m).prodMk (aemeasurable_tailTuple hB m)
  let φ (m : ℕ) : ℝ := condMutualInfoRVReal W₁ (Z m) C P
  have hstep : ∀ k : Fin M,
      condMutualInfoRVReal W₁ (A k) (fun ω ↦ ((prefixRV A k ω, suffixRV B k ω), C ω)) P -
        condMutualInfoRVReal W₁ (B k) (fun ω ↦ ((prefixRV A k ω, suffixRV B k ω), C ω)) P =
        φ (k.val + 1) - φ k.val := fun k ↦ by
    have hV : AEMeasurable (fun ω ↦ (prefixRV A k ω, suffixRV B k ω)) P :=
      (aemeasurable_headTuple hA k.val).prodMk (aemeasurable_tailTuple hB (k.val + 1))
    have hcA := condMutualInfoRVReal_prod_right hW₁ (hA k) hV hC
    have hcB := condMutualInfoRVReal_prod_right hW₁ (hB k) hV hC
    have heqA : condMutualInfoRVReal W₁
        (fun ω ↦ (A k ω, prefixRV A k ω, suffixRV B k ω)) C P = φ (k.val + 1) := by
      dsimp only [φ]; rw [condMutualInfoRVReal_eq_cond_sub hW₁ ((hA k).prodMk hV) hC,
        condMutualInfoRVReal_eq_cond_sub hW₁ (hZ (k.val + 1)) hC,
        condEntropyRVReal_eq_of_mutual_comp hW₁ (((hA k).prodMk hV).prodMk hC)
          ((hZ (k.val + 1)).prodMk hC)
          (fun z ↦ ((fun r ↦ if h : r.1 = k then cast (congrArg α h.symm) z.1.1 else
            z.1.2.1 ⟨r.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.2) (Fin.val_ne_of_ne h)⟩,
            z.1.2.2), z.2))
          (fun z ↦ ((z.1.1 ⟨k, Nat.lt_succ_self k.val⟩,
            fun r ↦ z.1.1 ⟨r.1, Nat.lt_succ_of_lt r.2⟩, z.1.2), z.2))
          (fun ω ↦ by
            ext1 <;> [ext1; rfl] <;> [funext r; rfl]
            dsimp [Z, headTuple]
            split_ifs with h <;> [exact cast_apply_eq h (fun i ↦ A i ω); rfl])
          (fun _ ↦ rfl)]
    have heqB : condMutualInfoRVReal W₁
        (fun ω ↦ (B k ω, prefixRV A k ω, suffixRV B k ω)) C P = φ k.val := by
      dsimp only [φ]; rw [condMutualInfoRVReal_eq_cond_sub hW₁ ((hB k).prodMk hV) hC,
        condMutualInfoRVReal_eq_cond_sub hW₁ (hZ k.val) hC,
        condEntropyRVReal_eq_of_mutual_comp hW₁ (((hB k).prodMk hV).prodMk hC)
          ((hZ k.val).prodMk hC)
          (fun z ↦ ((z.1.2.1, fun r ↦ if h : r.1 = k then cast (congrArg β h.symm) z.1.1 else
            z.1.2.2 ⟨r.1, Nat.succ_le_of_lt (lt_of_le_of_ne r.2 (Fin.val_ne_of_ne h).symm)⟩),
            z.2))
          (fun z ↦ ((z.1.2 ⟨k, le_rfl⟩, z.1.1,
            fun r ↦ z.1.2 ⟨r.1, Nat.le_of_succ_le r.2⟩), z.2))
          (fun ω ↦ by
            ext1 <;> [ext1; rfl] <;> [rfl; funext r]
            dsimp [Z, tailTuple]
            split_ifs with h <;> [exact cast_apply_eq h (fun i ↦ B i ω); rfl])
          (fun _ ↦ rfl)]
    linarith
  have hsum : (∑ k : Fin M,
      (condMutualInfoRVReal W₁ (A k) (fun ω ↦ ((prefixRV A k ω, suffixRV B k ω), C ω)) P -
        condMutualInfoRVReal W₁ (B k) (fun ω ↦ ((prefixRV A k ω, suffixRV B k ω), C ω)) P)) =
      φ M - φ 0 := by simp_rw [hstep, finite_telescoping_sum M φ]
  rw [hsum]
  have hM : φ M = condMutualInfoRVReal W₁ (fun ω k ↦ A k ω) C P := by
    dsimp only [φ]; rw [condMutualInfoRVReal_eq_cond_sub hW₁ (hZ M) hC,
      condMutualInfoRVReal_eq_cond_sub hW₁ (AEMeasurable.of_eval hA) hC,
      condEntropyRVReal_eq_of_mutual_comp hW₁ ((hZ M).prodMk hC)
        ((AEMeasurable.of_eval hA).prodMk hC)
        (fun z ↦ (fun k : Fin M ↦ z.1.1 ⟨k, k.isLt⟩, z.2))
        (fun z ↦ ((fun r : {r : Fin M // r.val < M} ↦ z.1 r.1,
          fun r : {r : Fin M // M ≤ r.val} ↦ False.elim (not_le_of_gt r.1.isLt r.2)), z.2))
        (fun _ ↦ rfl)
        (fun ω ↦ by
          ext1 <;> [ext1; rfl] <;>
            [rfl; (funext r; exact False.elim (not_le_of_gt r.1.isLt r.2))])]
  have h0 : φ 0 = condMutualInfoRVReal W₁ (fun ω k ↦ B k ω) C P := by
    dsimp only [φ]; rw [condMutualInfoRVReal_eq_cond_sub hW₁ (hZ 0) hC,
      condMutualInfoRVReal_eq_cond_sub hW₁ (AEMeasurable.of_eval hB) hC,
      condEntropyRVReal_eq_of_mutual_comp hW₁ ((hZ 0).prodMk hC)
        ((AEMeasurable.of_eval hB).prodMk hC)
        (fun z ↦ (fun k : Fin M ↦ z.1.2 ⟨k, Nat.zero_le _⟩, z.2))
        (fun z ↦ ((fun r : {r : Fin M // r.val < 0} ↦ False.elim (Nat.not_lt_zero _ r.2),
          fun r : {r : Fin M // 0 ≤ r.val} ↦ z.1 r.1), z.2))
        (fun _ ↦ rfl)
        (fun ω ↦ by
          ext1 <;> [ext1; rfl] <;> [(funext r; exact False.elim (Nat.not_lt_zero _ r.2)); rfl])]
  rw [hM, h0]

/-- **1D Mutual Information Chain Rule** along prefix slices `prefixRV A k`:
$I(W_0; A \mid C) = \sum_{k \in \mathrm{Fin}\,M} I(W_0; A_k \mid A_{< k}, C)$. -/
theorem condMutualInfoRVReal_pi_eq_sum_prefix
    {Ω W γ : Type*} [MeasurableSpace Ω] [Fintype W] [Fintype γ]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {M : ℕ} {α : Fin M → Type*} [∀ k, Fintype (α k)]
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {W₀ : Ω → W} {C : Ω → γ} {A : ∀ k : Fin M, Ω → α k} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW₀ : AEMeasurable W₀ P) (hC : AEMeasurable C P) (hA : ∀ k, AEMeasurable (A k) P) :
    condMutualInfoRVReal W₀ (fun ω k ↦ A k ω) C P =
      ∑ k : Fin M, condMutualInfoRVReal W₀ (A k) (fun ω ↦ (prefixRV A k ω, C ω)) P := by
  let B : ∀ _ : Fin M, Ω → Unit := fun _ _ ↦ ()
  have hB : ∀ k, AEMeasurable (B k) P := fun _ ↦ aemeasurable_const
  have hcs := csiszar_sum_identity_1d hW₀ hC hA hB
  have hB0 : condMutualInfoRVReal W₀ (fun ω k ↦ B k ω) C P = 0 := by
    rw [condMutualInfoRVReal_comm hW₀ (AEMeasurable.of_eval hB) hC,
      condMutualInfoRVReal_eq_cond_sub (AEMeasurable.of_eval hB) hW₀ hC,
      condEntropyRVReal_const_left (fun _ ↦ ()) hC,
      condEntropyRVReal_const_left (fun _ ↦ ()) (hW₀.prodMk hC), sub_self]
  rw [hB0, sub_zero] at hcs; rw [hcs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hV : AEMeasurable (fun ω ↦ ((prefixRV A k ω, suffixRV B k ω), C ω)) P :=
    ((aemeasurable_headTuple hA k.val).prodMk (aemeasurable_tailTuple hB (k.val + 1))).prodMk hC
  have hBk0 : condMutualInfoRVReal W₀ (B k)
      (fun ω ↦ ((prefixRV A k ω, suffixRV B k ω), C ω)) P = 0 := by
    rw [condMutualInfoRVReal_comm hW₀ (hB k) hV,
      condMutualInfoRVReal_eq_cond_sub (hB k) hW₀ hV,
      condEntropyRVReal_const_left () hV,
      condEntropyRVReal_const_left () (hW₀.prodMk hV), sub_self]
  rw [hBk0, sub_zero]
  exact condMutualInfoRVReal_eq_of_mutual_comp hW₀ (hA k) hV
    ((aemeasurable_headTuple hA k.val).prodMk hC)
    (fun z ↦ (z.1.1, z.2)) (fun z ↦ ((z.1, fun _ ↦ ()), z.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The converse auxiliary tuple $Q_{j,i}$ defined in Appendix A Eq. (48):
$Q_{j,i} := (Y_j^{i-1}, Y_{[1,j-1]}^n, Y_{2,j,i+1}^n, Y_{2,[j+1,L]}^n, X_{2,[1,L]}^n, W_0)$. -/
def converseAuxQ {Ω α₀ : Type*} {L n : ℕ} {X₂ Y Y₂ : Fin L → Type*}
    (W₀ : Ω → α₀) (X₂_rv : ∀ j : Fin L, Fin n → Ω → X₂ j)
    (Y_rv : ∀ j : Fin L, Fin n → Ω → Y j) (Y₂_rv : ∀ j : Fin L, Fin n → Ω → Y₂ j)
    (j : Fin L) (i : Fin n) (ω : Ω) :=
  (prefixRV (Y_rv j) i ω, prefixRV (fun j' ω' i' ↦ Y_rv j' i' ω') j ω,
    suffixRV (Y₂_rv j) i ω, suffixRV (fun j' ω' i' ↦ Y₂_rv j' i' ω') j ω,
    (fun j' i' ↦ X₂_rv j' i' ω), W₀ ω)

variable {Ω α₀ α₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace α₀] [MeasurableSpace α₁]
  {L n : ℕ} {X₂ Y Y₂ : Fin L → Type*}
  [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSpace (Y₂ j)]

private lemma aemeasurable_converseAuxQ {P : Measure Ω} {W₀ : Ω → α₀}
    {X₂_rv : ∀ j : Fin L, Fin n → Ω → X₂ j} {Y_rv : ∀ j : Fin L, Fin n → Ω → Y j}
    {Y₂_rv : ∀ j : Fin L, Fin n → Ω → Y₂ j}
    (hW₀ : AEMeasurable W₀ P) (hX₂ : ∀ j i, AEMeasurable (X₂_rv j i) P)
    (hY : ∀ j i, AEMeasurable (Y_rv j i) P) (hY₂ : ∀ j i, AEMeasurable (Y₂_rv j i) P)
    (j : Fin L) (i : Fin n) :
    AEMeasurable (converseAuxQ W₀ X₂_rv Y_rv Y₂_rv j i) P :=
  (aemeasurable_headTuple (hY j) i.val).prodMk <|
    (aemeasurable_headTuple (fun j' ↦ AEMeasurable.of_eval (fun i' ↦ hY j' i')) j.val).prodMk <|
    (aemeasurable_tailTuple (hY₂ j) (i.val + 1)).prodMk <|
    (aemeasurable_tailTuple (fun j' ↦ AEMeasurable.of_eval (fun i' ↦ hY₂ j' i'))
      (j.val + 1)).prodMk <|
    (AEMeasurable.of_eval fun j' ↦ AEMeasurable.of_eval fun i' ↦ hX₂ j' i').prodMk hW₀

variable [Fintype α₀] [Fintype α₁] [MeasurableSingletonClass α₀] [MeasurableSingletonClass α₁]
  [∀ j, MeasurableSingletonClass (X₂ j)] [∀ j, MeasurableSingletonClass (Y j)]
  [∀ j, MeasurableSingletonClass (Y₂ j)]

/-- **2D Parallel Csiszár Sum Identity** (Appendix A, Eqs. (46)–(50); Csiszár–Körner 1978, Lemma 7):
$I(W_1; Y_{[1,L]}^n \mid X_{2,[1,L]}^n, W_0) - I(W_1; Y_{2,[1,L]}^n \mid X_{2,[1,L]}^n, W_0) =
\sum_{j=1}^L \sum_{i=1}^n [I(W_1; Y_{j,i} \mid X_{2,j,i}, Q_{j,i}) -
I(W_1; Y_{2,j,i} \mid X_{2,j,i}, Q_{j,i})]$. -/
theorem csiszar_sum_identity
    [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    {W₀ : Ω → α₀} {W₁ : Ω → α₁}
    {X₂_rv : ∀ j : Fin L, Fin n → Ω → X₂ j} {Y_rv : ∀ j : Fin L, Fin n → Ω → Y j}
    {Y₂_rv : ∀ j : Fin L, Fin n → Ω → Y₂ j} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW₀ : AEMeasurable W₀ P) (hW₁ : AEMeasurable W₁ P)
    (hX₂ : ∀ j i, AEMeasurable (X₂_rv j i) P) (hY : ∀ j i, AEMeasurable (Y_rv j i) P)
    (hY₂ : ∀ j i, AEMeasurable (Y₂_rv j i) P) :
    let X₂_all (ω : Ω) (j : Fin L) (i : Fin n) := X₂_rv j i ω
    let Y_all (ω : Ω) (j : Fin L) (i : Fin n) := Y_rv j i ω
    let Y₂_all (ω : Ω) (j : Fin L) (i : Fin n) := Y₂_rv j i ω
    let Q := converseAuxQ W₀ X₂_rv Y_rv Y₂_rv
    condMutualInfoRVReal W₁ Y_all (fun ω ↦ (X₂_all ω, W₀ ω)) P -
        condMutualInfoRVReal W₁ Y₂_all (fun ω ↦ (X₂_all ω, W₀ ω)) P =
      ∑ j : Fin L, ∑ i : Fin n,
        (condMutualInfoRVReal W₁ (Y_rv j i) (fun ω ↦ (X₂_rv j i ω, Q j i ω)) P -
          condMutualInfoRVReal W₁ (Y₂_rv j i) (fun ω ↦ (X₂_rv j i ω, Q j i ω)) P) := by
  intro X₂_all Y_all Y₂_all Q
  have hX₂_all : AEMeasurable X₂_all P :=
    AEMeasurable.of_eval fun j ↦ AEMeasurable.of_eval fun i ↦ hX₂ j i
  have hYj : ∀ j, AEMeasurable (fun ω i ↦ Y_rv j i ω) P :=
    fun j ↦ AEMeasurable.of_eval fun i ↦ hY j i
  have hY₂j : ∀ j, AEMeasurable (fun ω i ↦ Y₂_rv j i ω) P :=
    fun j ↦ AEMeasurable.of_eval fun i ↦ hY₂ j i
  rw [csiszar_sum_identity_1d hW₁ (hX₂_all.prodMk hW₀) hYj hY₂j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hCj : AEMeasurable (fun ω ↦ ((prefixRV (fun j' ω' i' ↦ Y_rv j' i' ω') j ω,
      suffixRV (fun j' ω' i' ↦ Y₂_rv j' i' ω') j ω), X₂_all ω, W₀ ω)) P :=
    ((aemeasurable_headTuple hYj j.val).prodMk
      (aemeasurable_tailTuple hY₂j (j.val + 1))).prodMk (hX₂_all.prodMk hW₀)
  rw [csiszar_sum_identity_1d hW₁ hCj (hY j) (hY₂ j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hCji : AEMeasurable (fun ω ↦ ((prefixRV (Y_rv j) i ω, suffixRV (Y₂_rv j) i ω),
      (prefixRV (fun j' ω' i' ↦ Y_rv j' i' ω') j ω,
       suffixRV (fun j' ω' i' ↦ Y₂_rv j' i' ω') j ω), X₂_all ω, W₀ ω)) P :=
    ((aemeasurable_headTuple (hY j) i.val).prodMk
      (aemeasurable_tailTuple (hY₂ j) (i.val + 1))).prodMk hCj
  have hQji : AEMeasurable (fun ω ↦ (X₂_rv j i ω, Q j i ω)) P :=
    (hX₂ j i).prodMk (aemeasurable_converseAuxQ hW₀ hX₂ hY hY₂ j i)
  rw [condMutualInfoRVReal_eq_of_mutual_comp hW₁ (hY j i) hCji hQji
      (fun z ↦ (z.2.2.1 j i, z.1.1, z.2.1.1, z.1.2, z.2.1.2, z.2.2.1, z.2.2.2))
      (fun z ↦ ((z.2.1, z.2.2.2.1), (z.2.2.1, z.2.2.2.2.1), z.2.2.2.2.2.1, z.2.2.2.2.2.2))
      (fun _ ↦ rfl) (fun _ ↦ rfl),
    condMutualInfoRVReal_eq_of_mutual_comp hW₁ (hY₂ j i) hCji hQji
      (fun z ↦ (z.2.2.1 j i, z.1.1, z.2.1.1, z.1.2, z.2.1.2, z.2.2.1, z.2.2.2))
      (fun z ↦ ((z.2.1, z.2.2.2.1), (z.2.2.1, z.2.2.2.2.1), z.2.2.2.2.2.1, z.2.2.2.2.2.2))
      (fun _ ↦ rfl) (fun _ ↦ rfl)]

/-- **Appendix A Eq. (50) Converse Confidential-Rate Bound**:
$n R_1 \le \sum_{j=1}^L \sum_{i=1}^n [I(W_1; Y_{j,i} \mid X_{2,j,i}, Q_{j,i}) -
I(W_1; Y_{2,j,i} \mid X_{2,j,i}, Q_{j,i})] + n(\epsilon + \delta)$. -/
theorem converse_secrecy_rate_bound
    [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    {R₁ ε δ : ℝ} {W₀ : Ω → α₀} {W₁ : Ω → α₁}
    {X₂_rv : ∀ j : Fin L, Fin n → Ω → X₂ j} {Y_rv : ∀ j : Fin L, Fin n → Ω → Y j}
    {Y₂_rv : ∀ j : Fin L, Fin n → Ω → Y₂ j} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW₀ : AEMeasurable W₀ P) (hW₁ : AEMeasurable W₁ P)
    (hX₂ : ∀ j i, AEMeasurable (X₂_rv j i) P) (hY : ∀ j i, AEMeasurable (Y_rv j i) P)
    (hY₂ : ∀ j i, AEMeasurable (Y₂_rv j i) P)
    (hR₁ : (n : ℝ) * R₁ ≤ shannonEntropyRVReal W₁ P)
    (hFano : condEntropyRVReal (fun ω ↦ (W₀ ω, W₁ ω))
      (fun ω j i ↦ Y_rv j i ω) P ≤ (n : ℝ) * δ)
    (hSec : shannonEntropyRVReal W₁ P ≤
      condEntropyRVReal W₁ (fun ω ↦ ((fun j i ↦ Y₂_rv j i ω),
        (fun j i ↦ X₂_rv j i ω), W₀ ω)) P + (n : ℝ) * ε) :
    let Q := converseAuxQ W₀ X₂_rv Y_rv Y₂_rv
    (n : ℝ) * R₁ ≤
      (∑ j : Fin L, ∑ i : Fin n,
        (condMutualInfoRVReal W₁ (Y_rv j i) (fun ω ↦ (X₂_rv j i ω, Q j i ω)) P -
          condMutualInfoRVReal W₁ (Y₂_rv j i) (fun ω ↦ (X₂_rv j i ω, Q j i ω)) P)) +
        (n : ℝ) * (ε + δ) := by
  intro Q
  have hstep := (converse_secrecy_fano_step hW₀ hW₁
    (AEMeasurable.of_eval fun j ↦ AEMeasurable.of_eval fun i ↦ hX₂ j i)
    (AEMeasurable.of_eval fun j ↦ AEMeasurable.of_eval fun i ↦ hY j i)
    (AEMeasurable.of_eval fun j ↦ AEMeasurable.of_eval fun i ↦ hY₂ j i)
    hR₁ hFano hSec).2
  rwa [csiszar_sum_identity hW₀ hW₁ hX₂ hY hY₂] at hstep

/-- **Appendix A Eqs. (51)–(53) Converse Common-Rate Step**:
under $n R_0 \le H(W_0)$ and $H(W_0, W_1 \mid Y_{[1,L]}^n) \le n \delta$,
$n R_0 \le I(W_0; Y_{[1,L]}^n) + n \delta \le
\sum_{j=1}^L \sum_{i=1}^n I(Q_{j,i}, X_{2,j,i}; Y_{j,i}) + n \delta$. -/
theorem converse_common_rate_step
    [∀ j, Finite (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Finite (Y₂ j)]
    {R₀ δ : ℝ} {W₀ : Ω → α₀} {W₁ : Ω → α₁}
    {X₂_rv : ∀ j : Fin L, Fin n → Ω → X₂ j} {Y_rv : ∀ j : Fin L, Fin n → Ω → Y j}
    {Y₂_rv : ∀ j : Fin L, Fin n → Ω → Y₂ j} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW₀ : AEMeasurable W₀ P) (hW₁ : AEMeasurable W₁ P)
    (hX₂ : ∀ j i, AEMeasurable (X₂_rv j i) P) (hY : ∀ j i, AEMeasurable (Y_rv j i) P)
    (hY₂ : ∀ j i, AEMeasurable (Y₂_rv j i) P)
    (hR₀ : (n : ℝ) * R₀ ≤ shannonEntropyRVReal W₀ P)
    (hFano : condEntropyRVReal (fun ω ↦ (W₀ ω, W₁ ω))
      (fun ω j i ↦ Y_rv j i ω) P ≤ (n : ℝ) * δ) :
    let _ : ∀ j, Fintype (X₂ j) := fun j ↦ Fintype.ofFinite (X₂ j)
    let _ : ∀ j, Fintype (Y₂ j) := fun j ↦ Fintype.ofFinite (Y₂ j)
    let Y_all (ω : Ω) (j : Fin L) (i : Fin n) := Y_rv j i ω
    let Q := converseAuxQ W₀ X₂_rv Y_rv Y₂_rv
    (n : ℝ) * R₀ ≤ (mutualInfoRV W₀ Y_all P).toReal + (n : ℝ) * δ ∧
      (mutualInfoRV W₀ Y_all P).toReal ≤
        ∑ j : Fin L, ∑ i : Fin n,
          (mutualInfoRV (fun ω ↦ (Q j i ω, X₂_rv j i ω)) (Y_rv j i) P).toReal ∧
      (n : ℝ) * R₀ ≤
        (∑ j : Fin L, ∑ i : Fin n,
          (mutualInfoRV (fun ω ↦ (Q j i ω, X₂_rv j i ω)) (Y_rv j i) P).toReal) +
          (n : ℝ) * δ := by
  intro _ _ Y_all Q
  have hY_all : AEMeasurable Y_all P :=
    AEMeasurable.of_eval fun j ↦ AEMeasurable.of_eval fun i ↦ hY j i
  have hYj : ∀ j, AEMeasurable (fun ω i ↦ Y_rv j i ω) P :=
    fun j ↦ AEMeasurable.of_eval fun i ↦ hY j i
  have hFano_W₀ : condEntropyRVReal W₀ Y_all P ≤ (n : ℝ) * δ := by
    have hswap : condEntropyRVReal (fun ω ↦ (W₁ ω, W₀ ω)) Y_all P =
        condEntropyRVReal (fun ω ↦ (W₀ ω, W₁ ω)) Y_all P := by
      change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (W₀ ω, W₁ ω)) Y_all P = _
      exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hW₀.prodMk hW₁) hY_all
    have h1 := condEntropyRVReal_prod_left hW₁ hW₀ hY_all
    have h2 : 0 ≤ condEntropyRVReal W₁ (fun ω ↦ (W₀ ω, Y_all ω)) P :=
      condEntropyRVReal_nonneg _ _ P
    linarith
  have h39 : (n : ℝ) * R₀ ≤ (mutualInfoRV W₀ Y_all P).toReal + (n : ℝ) * δ := by
    have hmi := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hW₀ hY_all; linarith
  have h40_1 : (mutualInfoRV W₀ Y_all P).toReal =
      condMutualInfoRVReal W₀ Y_all (fun _ : Ω ↦ ()) P := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hW₀ hY_all,
      condMutualInfoRVReal_eq_cond_sub hW₀ hY_all aemeasurable_const,
      condEntropyRVReal_const_right () hW₀,
      condEntropyRVReal_eq_of_mutual_comp hW₀ (hY_all.prodMk aemeasurable_const) hY_all
        Prod.fst (fun y ↦ (y, ())) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have h41 : (mutualInfoRV W₀ Y_all P).toReal ≤
      ∑ j : Fin L, ∑ i : Fin n,
        (mutualInfoRV (fun ω ↦ (Q j i ω, X₂_rv j i ω)) (Y_rv j i) P).toReal := by
    rw [h40_1, condMutualInfoRVReal_pi_eq_sum_prefix hW₀ aemeasurable_const hYj]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hCj : AEMeasurable (fun ω ↦ (prefixRV (fun j' ω' i' ↦ Y_rv j' i' ω') j ω, ())) P :=
      (aemeasurable_headTuple hYj j.val).prodMk aemeasurable_const
    rw [condMutualInfoRVReal_pi_eq_sum_prefix hW₀ hCj (hY j)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hCji : AEMeasurable (fun ω ↦ (prefixRV (Y_rv j) i ω,
        prefixRV (fun j' ω' i' ↦ Y_rv j' i' ω') j ω, ())) P :=
      (aemeasurable_headTuple (hY j) i.val).prodMk hCj
    have hQX : AEMeasurable (fun ω ↦ (Q j i ω, X₂_rv j i ω)) P :=
      (aemeasurable_converseAuxQ hW₀ hX₂ hY hY₂ j i).prodMk (hX₂ j i)
    rw [condMutualInfoRVReal_comm hW₀ (hY j i) hCji,
      condMutualInfoRVReal_eq_cond_sub (hY j i) hW₀ hCji,
      mutualInfoRV_comm hQX (hY j i),
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hY j i) hQX]
    have hle1 := condEntropyRVReal_le_shannonEntropyRVReal (hY j i) hCji
    have hle2 : condEntropyRVReal (Y_rv j i) (fun ω ↦ (Q j i ω, X₂_rv j i ω)) P ≤
        condEntropyRVReal (Y_rv j i)
          (fun ω ↦ (W₀ ω, prefixRV (Y_rv j) i ω,
            prefixRV (fun j' ω' i' ↦ Y_rv j' i' ω') j ω, ())) P := by
      change _ ≤ condEntropyRVReal (Y_rv j i)
        ((fun zx ↦ (zx.1.2.2.2.2.2, zx.1.1, zx.1.2.1, ())) ∘
          fun ω ↦ (Q j i ω, X₂_rv j i ω)) P
      exact condEntropyRVReal_le_comp_right (hY j i) hQX Measurable.of_discrete
    linarith
  exact ⟨h39, h41, by linarith⟩

/-- **Appendix A Eqs. (54)–(55) Time-Sharing Averaging & Auxiliary Identification Bound**:
setting $U_{j,i} = (Q_{j,i}, W_1)$ and dividing Eqs. (50) and (53) by blocklength $n > 0$ yields
the single-letter converse bounds (55). -/
theorem converse_time_sharing_bound
    (hn : 0 < n) [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    {R₀ R₁ ε δ : ℝ} {W₀ : Ω → α₀} {W₁ : Ω → α₁}
    {X₂_rv : ∀ j : Fin L, Fin n → Ω → X₂ j} {Y_rv : ∀ j : Fin L, Fin n → Ω → Y j}
    {Y₂_rv : ∀ j : Fin L, Fin n → Ω → Y₂ j} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW₀ : AEMeasurable W₀ P) (hW₁ : AEMeasurable W₁ P)
    (hX₂ : ∀ j i, AEMeasurable (X₂_rv j i) P) (hY : ∀ j i, AEMeasurable (Y_rv j i) P)
    (hY₂ : ∀ j i, AEMeasurable (Y₂_rv j i) P)
    (hR₀ : (n : ℝ) * R₀ ≤ shannonEntropyRVReal W₀ P)
    (hR₁ : (n : ℝ) * R₁ ≤ shannonEntropyRVReal W₁ P)
    (hFano : condEntropyRVReal (fun ω ↦ (W₀ ω, W₁ ω))
      (fun ω j i ↦ Y_rv j i ω) P ≤ (n : ℝ) * δ)
    (hSec : shannonEntropyRVReal W₁ P ≤
      condEntropyRVReal W₁ (fun ω ↦ ((fun j i ↦ Y₂_rv j i ω),
        (fun j i ↦ X₂_rv j i ω), W₀ ω)) P + (n : ℝ) * ε) :
    let Q := converseAuxQ W₀ X₂_rv Y_rv Y₂_rv
    let U (j : Fin L) (i : Fin n) (ω : Ω) := (Q j i ω, W₁ ω)
    R₁ ≤ (∑ j : Fin L, (∑ i : Fin n,
          (condMutualInfoRVReal (U j i) (Y_rv j i) (fun ω ↦ (X₂_rv j i ω, Q j i ω)) P -
            condMutualInfoRVReal (U j i) (Y₂_rv j i) (fun ω ↦ (X₂_rv j i ω, Q j i ω)) P)) /
          (n : ℝ)) + (ε + δ) ∧
      R₀ ≤ (∑ j : Fin L, (∑ i : Fin n,
          (mutualInfoRV (fun ω ↦ (Q j i ω, X₂_rv j i ω)) (Y_rv j i) P).toReal) /
          (n : ℝ)) + δ := by
  intro Q U
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsec_bound := converse_secrecy_rate_bound hW₀ hW₁ hX₂ hY hY₂ hR₁ hFano hSec
  have hcom_bound := (converse_common_rate_step hW₀ hW₁ hX₂ hY hY₂ hR₀ hFano).2.2
  have hU_eq : ∀ (j : Fin L) (i : Fin n),
      condMutualInfoRVReal (U j i) (Y_rv j i) (fun ω ↦ (X₂_rv j i ω, Q j i ω)) P -
        condMutualInfoRVReal (U j i) (Y₂_rv j i) (fun ω ↦ (X₂_rv j i ω, Q j i ω)) P =
      condMutualInfoRVReal W₁ (Y_rv j i) (fun ω ↦ (X₂_rv j i ω, Q j i ω)) P -
        condMutualInfoRVReal W₁ (Y₂_rv j i) (fun ω ↦ (X₂_rv j i ω, Q j i ω)) P := fun j i ↦ by
    have hQji := aemeasurable_converseAuxQ hW₀ hX₂ hY hY₂ j i
    rw [condMutualInfoRVReal_prod_self_left hQji hW₁ (hY j i) (hX₂ j i),
      condMutualInfoRVReal_prod_self_left hQji hW₁ (hY₂ j i) (hX₂ j i)]
  simp_rw [hU_eq, ← Finset.sum_div]
  refine ⟨?_, ?_⟩
  · rw [← sub_le_iff_le_add, le_div_iff₀ hn_pos]; linarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ hn_pos]; linarith

end Converse

end Papers.arxiv_0910_4613

end
