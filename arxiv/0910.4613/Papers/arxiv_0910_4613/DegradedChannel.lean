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

public import Papers.arxiv_0910_4613.ParallelChannel

/-!
# Section II.C & Appendix B: Parallel CMAC-CM With Degraded Subchannels (Theorem 2)

Formalizes Section II.C and Appendix B of Ruoheng Liu, Yingbin Liang, and H. Vincent Poor,
*"Fading Cognitive Multiple-Access Channels With Confidential Messages"* (`arXiv:0910.4613v1`):

1. **Conditionally Degraded Subchannels (Section II.C, Eqs. 4–6)**:
   - `destChannel`, `user2Channel`, `destChannel_apply_fintype`, `user2Channel_apply_fintype`.
   - `IsCondDegradedUser2` ($j \in \mathcal{A}$, Eq. 4) and `IsCondDegradedDest`
     ($j \in \bar{\mathcal{A}}$, Eq. 5).
   - `parallelCMACChannel_apply_of_condDegraded` (Eq. 6): product decomposition of the parallel
     channel across $\mathcal{A}$ and $\bar{\mathcal{A}} = \mathcal{A}^c$.
2. **Markov Chains & Vanishing Conditional Mutual Information (Appendix B, Eqs. 58, 62, 63, 67)**:
   - `condMutualInfoRVReal_eq_zero_of_factor`: factorization criterion for conditional independence.
   - `condMutualInfoRVReal_rvQ_rvY_eq_zero` (Eq. 58: $Q_j \to (X_{1,j}, X_{2,j}) \to Y_j$) and
     `subchannelCommonRate_le_input_mutualInfo` ($I(Q_j, X_{2,j}; Y_j) \le
     I(X_{1,j}, X_{2,j}; Y_j)$).
   - `condMutualInfoRVReal_rvU_rvY_given_rvX₁_eq_zero` (Eq. 67:
     $(Q_j, U_j, Y_{2,j}) \to (X_{1,j}, X_{2,j}) \to Y_j$).
   - `condMutualInfoRVReal_eq_zero_of_isCondDegradedDest` (Eq. 62:
     $I(Q_j, U_j; Y_j \mid X_{2,j}, Y_{2,j}) = 0$ for $j \in \bar{\mathcal{A}}$).
   - `condMutualInfoRVReal_eq_zero_of_isCondDegradedUser2` (Eq. 63 / 66:
     $I(X_{1,j}; Y_{2,j} \mid Y_j, X_{2,j}, Q_j) = 0$ for $j \in \mathcal{A}$).
3. **Degraded Secrecy Capacity Region & Theorem 2 (Eq. 7 & Appendix B)**:
   - `degradedSecrecyCapacityRegion` ($\mathcal{C}_s^{[\mathrm{D}]}$, Eq. 7).
   - `degradedSecrecyCapacityRegion_subset_parallel` (Appendix B Achievability, Eq. 56).
   - `subchannelSecrecyRate_nonpos_of_isCondDegradedDest` (Appendix B Eq. 61),
     `subchannelSecrecyRate_le_of_isCondDegradedUser2` (Appendix B Eqs. 64–66), and
     `parallelSecrecyCapacityRegion_subset_degraded` (Appendix B Converse).
   - `degradedSecrecyCapacityRegion_eq_parallelSecrecyCapacityRegion` (**Theorem 2**:
     $\mathcal{C}_s^{[\mathrm{D}]} = \mathcal{C}_s^{[\mathrm{P}]}$).
   - `exists_bool_degraded_cmac_pos_rates`: concrete non-degenerate intended-domain witness on
     `Bool` alphabets satisfying `IsCondDegradedUser2` and `IsCondDegradedDest` with strictly
     positive confidential and common rates in $\mathcal{C}_s^{[\mathrm{D}]}$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0910_4613

/-! ### Section II.C: Conditionally Degraded Subchannels (Eqs. 4–6) -/

section DegradedDefinitions

variable {X₁ X₂ Y Y₂ : Type*}

/-- Marginal destination transition kernel $W_{1,j}(y_j \mid x_{1,j}, x_{2,j})$ obtained by
projecting $W_j(y_j, y_{2,j} \mid x_{1,j}, x_{2,j})$ onto $Y_j$. -/
def destChannel (W : (X₁ × X₂ → PMF (Y × Y₂))) : X₁ × X₂ → PMF Y :=
  fun x ↦ (W x).map Prod.fst

/-- Definitional unfolding of `destChannel`. -/
lemma destChannel_def (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    destChannel W = fun x ↦ (W x).map Prod.fst := rfl

/-- Marginal user-2 transition kernel $W_{2,j}(y_{2,j} \mid x_{1,j}, x_{2,j})$ obtained by
projecting $W_j(y_j, y_{2,j} \mid x_{1,j}, x_{2,j})$ onto $Y_{2,j}$. -/
def user2Channel (W : (X₁ × X₂ → PMF (Y × Y₂))) : X₁ × X₂ → PMF Y₂ :=
  fun x ↦ (W x).map Prod.snd

/-- Definitional unfolding of `user2Channel`. -/
lemma user2Channel_def (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    user2Channel W = fun x ↦ (W x).map Prod.snd := rfl

/-- On a finite user-2 output alphabet `Y₂`, `destChannel W (x₁, x₂) y = ∑ y₂, W (x₁, x₂) (y, y₂)`.
-/
theorem destChannel_apply_fintype [Fintype Y₂]
    (W : (X₁ × X₂ → PMF (Y × Y₂))) (x₁ : X₁) (x₂ : X₂) (y : Y) :
    destChannel W (x₁, x₂) y = ∑ y₂ : Y₂, W (x₁, x₂) (y, y₂) := by
  classical
  rw [destChannel_def, PMF.map_apply, _root_.tsum_prod',
    tsum_eq_single y fun y' hy' ↦ by simp [hy'.symm], tsum_fintype]
  simp

/-- On a finite destination output alphabet `Y`,
`user2Channel W (x₁, x₂) y₂ = ∑ y, W (x₁, x₂) (y, y₂)`. -/
theorem user2Channel_apply_fintype [Fintype Y]
    (W : (X₁ × X₂ → PMF (Y × Y₂))) (x₁ : X₁) (x₂ : X₂) (y₂ : Y₂) :
    user2Channel W (x₁, x₂) y₂ = ∑ y : Y, W (x₁, x₂) (y, y₂) := by
  classical
  rw [user2Channel_def, PMF.map_apply, _root_.tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [tsum_eq_single y₂ fun y₂' hy₂' ↦ by simp [hy₂'.symm]]
  simp

/-- **Conditionally degraded user-2 subchannel** ($j \in \mathcal{A}$, Section II.C, Eq. (4)):
given $x_{2,j}$, the output at user 2 is conditionally degraded from the output at the destination:
$p(y_j, y_{2,j} \mid x_{1,j}, x_{2,j}) = p(y_j \mid x_{1,j}, x_{2,j}) p(y_{2,j} \mid y_j, x_{2,j})$.
-/
def IsCondDegradedUser2 (W : (X₁ × X₂ → PMF (Y × Y₂))) : Prop :=
  ∃ D₂ : (Y × X₂ → PMF Y₂),
    ∀ (x₁ : X₁) (x₂ : X₂) (y : Y) (y₂ : Y₂),
      W (x₁, x₂) (y, y₂) = destChannel W (x₁, x₂) y * D₂ (y, x₂) y₂

/-- Definitional unfolding of `IsCondDegradedUser2`. -/
lemma isCondDegradedUser2_def (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    IsCondDegradedUser2 W =
      (∃ D₂ : (Y × X₂ → PMF Y₂),
        ∀ (x₁ : X₁) (x₂ : X₂) (y : Y) (y₂ : Y₂),
          W (x₁, x₂) (y, y₂) = destChannel W (x₁, x₂) y * D₂ (y, x₂) y₂) := rfl

/-- **Conditionally degraded destination subchannel** ($j \in \bar{\mathcal{A}}$, Section II.C,
Eq. (5)): given $x_{2,j}$, the output at the destination is conditionally degraded from user 2:
$p(y_j, y_{2,j} \mid x_{1,j}, x_{2,j}) =
p(y_{2,j} \mid x_{1,j}, x_{2,j}) p(y_j \mid y_{2,j}, x_{2,j})$. -/
def IsCondDegradedDest (W : (X₁ × X₂ → PMF (Y × Y₂))) : Prop :=
  ∃ D₁ : (Y₂ × X₂ → PMF Y),
    ∀ (x₁ : X₁) (x₂ : X₂) (y : Y) (y₂ : Y₂),
      W (x₁, x₂) (y, y₂) = user2Channel W (x₁, x₂) y₂ * D₁ (y₂, x₂) y

/-- Definitional unfolding of `IsCondDegradedDest`. -/
lemma isCondDegradedDest_def (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    IsCondDegradedDest W =
      (∃ D₁ : (Y₂ × X₂ → PMF Y),
        ∀ (x₁ : X₁) (x₂ : X₂) (y : Y) (y₂ : Y₂),
          W (x₁, x₂) (y, y₂) = user2Channel W (x₁, x₂) y₂ * D₁ (y₂, x₂) y) := rfl

/-- **Section II.C Eq. (6) Product Decomposition**: for a parallel CMAC-CM
with subchannel index partition $\mathcal{A} \subseteq \mathrm{Fin}\,L$ and complement
$\bar{\mathcal{A}} = \mathcal{A}^c$, the parallel transition distribution factors across
$\mathcal{A}$ and $\mathcal{A}^c$. -/
theorem parallelCMACChannel_apply_of_condDegraded
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type*} (A : Finset (Fin L))
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j)))
    (D₂ : ∀ j : Fin L, (Y j × X₂ j → PMF (Y₂ j)))
    (D₁ : ∀ j : Fin L, (Y₂ j × X₂ j → PMF (Y j)))
    (hA : ∀ j ∈ A, ∀ x₁ x₂ y y₂,
      W j (x₁, x₂) (y, y₂) = destChannel (W j) (x₁, x₂) y * D₂ j (y, x₂) y₂)
    (hAc : ∀ j ∈ Aᶜ, ∀ x₁ x₂ y y₂,
      W j (x₁, x₂) (y, y₂) = user2Channel (W j) (x₁, x₂) y₂ * D₁ j (y₂, x₂) y)
    (x₁ : ∀ j, X₁ j) (x₂ : ∀ j, X₂ j) (y : ∀ j, Y j × Y₂ j) :
    parallelCMACChannel W (x₁, x₂) y =
      (∏ j ∈ A, destChannel (W j) (x₁ j, x₂ j) (y j).1 * D₂ j ((y j).1, x₂ j) (y j).2) *
      (∏ j ∈ Aᶜ, user2Channel (W j) (x₁ j, x₂ j) (y j).2 * D₁ j ((y j).2, x₂ j) (y j).1) := by
  rw [parallelCMACChannel_apply, ← Finset.prod_compl_mul_prod A, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun j hj ↦ hA j hj (x₁ j) (x₂ j) (y j).1 (y j).2
  · exact Finset.prod_congr rfl fun j hj ↦ hAc j hj (x₁ j) (x₂ j) (y j).1 (y j).2

end DegradedDefinitions

/-! ### Factorization Criterion & Induced Subchannel Markov Chains (Appendix B) -/

section MarkovChains

private lemma measureReal_preimage_eq_sum {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} (hX : Measurable X)
    (S : Set Ω) (hS : MeasurableSet S) :
    P.real S = ∑ a : α, P.real (X ⁻¹' {a} ∩ S) := by
  have hunion : S = ⋃ a : α, (X ⁻¹' {a} ∩ S) := by ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun a : α ↦ X ⁻¹' {a} ∩ S) :=
    fun a₁ a₂ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hmeas : ∀ a : α, MeasurableSet (X ⁻¹' {a} ∩ S) :=
    fun a ↦ (hX (measurableSet_singleton a)).inter hS
  rw [Measure.real]
  nth_rw 1 [hunion]
  rw [measure_iUnion hdisj hmeas, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
  rfl

/-- **Factorization Criterion for Vanishing Conditional Mutual Information**: if the joint
probability $P_{\mathbb{R}}(A = a, B = b, C = c)$ factors as $\phi(a, c) \cdot \psi(b, c)$ for all
$(a, b, c)$, then $I_P(A; B \mid C) = 0$. -/
theorem condMutualInfoRVReal_eq_zero_of_factor
    {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (φ : α × γ → ℝ) (ψ : β × γ → ℝ)
    (hfac : ∀ (a : α) (b : β) (c : γ),
      P.real (A ⁻¹' {a} ∩ (B ⁻¹' {b} ∩ C ⁻¹' {c})) = φ (a, c) * ψ (b, c)) :
    condMutualInfoRVReal A B C P = 0 := by
  rw [condMutualInfoRVReal_eq_zero_iff hA.aemeasurable hB.aemeasurable hC.aemeasurable]
  intro a b c
  have hAC : ∀ a' : α, P.real (A ⁻¹' {a'} ∩ C ⁻¹' {c}) = φ (a', c) * ∑ b' : β, ψ (b', c) :=
    fun a' ↦ by
      rw [measureReal_preimage_eq_sum hB (A ⁻¹' {a'} ∩ C ⁻¹' {c})
        ((hA (measurableSet_singleton a')).inter (hC (measurableSet_singleton c)))]
      have hset : ∀ b' : β, B ⁻¹' {b'} ∩ (A ⁻¹' {a'} ∩ C ⁻¹' {c}) =
          A ⁻¹' {a'} ∩ (B ⁻¹' {b'} ∩ C ⁻¹' {c}) :=
        fun b' ↦ Set.ext fun _ ↦
          ⟨fun ⟨hb, ha, hc⟩ ↦ ⟨ha, hb, hc⟩, fun ⟨ha, hb, hc⟩ ↦ ⟨hb, ha, hc⟩⟩
      simp_rw [hset, hfac]; rw [← Finset.mul_sum]
  have hBC : P.real (B ⁻¹' {b} ∩ C ⁻¹' {c}) = (∑ a' : α, φ (a', c)) * ψ (b, c) := by
    rw [measureReal_preimage_eq_sum hA (B ⁻¹' {b} ∩ C ⁻¹' {c})
      ((hB (measurableSet_singleton b)).inter (hC (measurableSet_singleton c)))]
    simp_rw [hfac]; rw [← Finset.sum_mul]
  have hC_sum : P.real (C ⁻¹' {c}) = (∑ a' : α, φ (a', c)) * ∑ b' : β, ψ (b', c) := by
    rw [measureReal_preimage_eq_sum hA (C ⁻¹' {c}) (hC (measurableSet_singleton c))]
    simp_rw [hAC]; rw [← Finset.sum_mul]
  rw [hfac, hAC a, hBC, hC_sum]; ring

private lemma subchannelJointMeasure_real_slice
    {Q U X₁ X₂ Y Y₂ : Type*} [Finite Q] [Fintype U] [Fintype X₁] [Finite X₂]
    [Fintype Y] [Fintype Y₂] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) (q : Q) (x₂ : X₂)
    (S : Set (Q × U × X₁ × X₂ × Y × Y₂))
    (p_u : U → Prop) (p_x₁ : X₁ → Prop) (p_y : Y → Prop) (p_y₂ : Y₂ → Prop)
    [DecidablePred p_u] [DecidablePred p_x₁] [DecidablePred p_y] [DecidablePred p_y₂]
    (hS : ∀ ω : Q × U × X₁ × X₂ × Y × Y₂,
      ω ∈ S ↔ rvQ ω = q ∧ rvX₂ ω = x₂ ∧
        p_u (rvU ω) ∧ p_x₁ (rvX₁ ω) ∧ p_y (rvY ω) ∧ p_y₂ (rvY₂ ω)) :
    (subchannelJointMeasure pQX₂ pU pX₁ W).real S =
      ∑ u : U, if p_u u then
        ∑ x₁ : X₁, if p_x₁ x₁ then
          ∑ y : Y, if p_y y then
            ∑ y₂ : Y₂, if p_y₂ y₂ then
              (pQX₂ (q, x₂)).toReal * (pU q u).toReal * (pX₁ u x₁).toReal *
                (W (x₁, x₂) (y, y₂)).toReal
            else 0
          else 0
        else 0
      else 0 := by
  classical
  cases nonempty_fintype Q; cases nonempty_fintype X₂
  let p := subchannelJointPMF pQX₂ pU pX₁ W
  have h1 : (subchannelJointMeasure pQX₂ pU pX₁ W).real S =
      ∑ ω : Q × U × X₁ × X₂ × Y × Y₂, if ω ∈ S then (p ω).toReal else 0 := by
    rw [subchannelJointMeasure_def, Measure.real,
      p.toMeasure_apply MeasurableSet.of_discrete, tsum_fintype,
      ENNReal.toReal_sum fun ω _ ↦ by by_cases h : ω ∈ S <;> simp [h, p.apply_ne_top]]
    exact Finset.sum_congr rfl fun ω _ ↦ by by_cases h : ω ∈ S <;> simp [h]
  rw [h1, Fintype.sum_prod_type, Finset.sum_eq_single q (fun q' _ hq ↦
    Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h
      · exact False.elim (hq (((hS _).mp h).1))
      · rfl) (fun h ↦ False.elim (h (Finset.mem_univ q))), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_prod_type]
  by_cases hu : p_u u
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x₂ (fun x₂' _ hx₂ ↦
      Finset.sum_eq_zero fun _ _ ↦ by
        split_ifs with h
        · exact False.elim (hx₂ (((hS _).mp h).2.1))
        · rfl) (fun h ↦ False.elim (h (Finset.mem_univ x₂))), Fintype.sum_prod_type]
    by_cases hx₁ : p_x₁ x₁
    · simp only [hx₁, ↓reduceIte]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : p_y y
      · simp only [hy, ↓reduceIte]
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        have hiff : (q, u, x₁, x₂, y, y₂) ∈ S ↔ p_y₂ y₂ := by
          rw [hS]
          exact ⟨fun h ↦ h.2.2.2.2.2, fun hy₂ ↦ ⟨rfl, rfl, hu, hx₁, hy, hy₂⟩⟩
        by_cases hy₂ : p_y₂ y₂
        · simp only [hiff.mpr hy₂, hy₂, ↓reduceIte]
          dsimp only [p]
          rw [subchannelJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
        · simp only [mt hiff.mp hy₂, hy₂, ↓reduceIte]
      · simp only [hy, ↓reduceIte]
        refine Finset.sum_eq_zero fun y₂ _ ↦ ?_
        split_ifs with h
        · exact False.elim (hy (((hS _).mp h).2.2.2.2.1))
        · rfl
    · simp only [hx₁, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun y₂ _ ↦ ?_
      split_ifs with h
      · exact False.elim (hx₁ (((hS _).mp h).2.2.2.1))
      · rfl
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun x₁ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with h
    · exact False.elim (hu (((hS _).mp h).2.2.1))
    · rfl

/-- **Appendix B Eq. (58) Markov Chain** ($Q_j \to (X_{1,j}, X_{2,j}) \to Y_j$):
under `subchannelJointMeasure`, $I(Q_j; Y_j \mid X_{1,j}, X_{2,j}) = 0$. -/
theorem condMutualInfoRVReal_rvQ_rvY_eq_zero
    {Q U X₁ X₂ Y Y₂ : Type*} [Fintype Q] [Finite U] [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Finite Y₂] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    condMutualInfoRVReal rvQ rvY (fun ω ↦ (rvX₁ ω, rvX₂ ω))
      (subchannelJointMeasure pQX₂ pU pX₁ W) = 0 := by
  classical
  cases nonempty_fintype U; cases nonempty_fintype Y₂
  refine condMutualInfoRVReal_eq_zero_of_factor measurable_rvQ measurable_rvY (by fun_prop)
    (fun ⟨q, x₁, x₂⟩ ↦ ∑ u : U, (pQX₂ (q, x₂)).toReal * (pU q u).toReal * (pX₁ u x₁).toReal)
    (fun ⟨y, x₁, x₂⟩ ↦ ∑ y₂ : Y₂, (W (x₁, x₂) (y, y₂)).toReal)
    fun q y ⟨x₁, x₂⟩ ↦ ?_
  rw [subchannelJointMeasure_real_slice pQX₂ pU pX₁ W q x₂ _
    (fun _ ↦ True) (fun x₁' ↦ x₁' = x₁) (fun y' ↦ y' = y) (fun _ ↦ True)
    (fun _ ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      tauto)]
  simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- **Appendix B Eq. (57) Data-Processing Inequality**: under `subchannelJointMeasure`,
$I(Q_j, X_{2,j}; Y_j) \le I(X_{1,j}, X_{2,j}; Y_j)$ as a consequence of the Markov chain
$Q_j \to (X_{1,j}, X_{2,j}) \to Y_j$ (Eq. 58). -/
theorem subchannelCommonRate_le_input_mutualInfo
    {Q U X₁ X₂ Y Y₂ : Type*} [Finite Q] [Finite U] [Finite X₁] [Finite X₂] [Finite Y] [Finite Y₂]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    let P := subchannelJointMeasure pQX₂ pU pX₁ W
    subchannelCommonRate pQX₂ pU pX₁ W ≤
      (mutualInfoRV (fun ω ↦ (rvX₁ ω, rvX₂ ω)) rvY P).toReal := by
  intro P
  cases nonempty_fintype Q; cases nonempty_fintype X₁
  cases nonempty_fintype X₂; cases nonempty_fintype Y
  rw [subchannelCommonRate_def]
  have h1 := condMutualInfoRVReal_add_toReal_mutualInfoRV (P := P)
    (u := rvX₁) (y := rvY) (z := fun ω ↦ (rvQ ω, rvX₂ ω))
    (by fun_prop) (by fun_prop) (by fun_prop)
  have h2 := condMutualInfoRVReal_add_toReal_mutualInfoRV (P := P)
    (u := rvQ) (y := rvY) (z := fun ω ↦ (rvX₁ ω, rvX₂ ω))
    (by fun_prop) (by fun_prop) (by fun_prop)
  have h0 : condMutualInfoRVReal rvQ rvY (fun ω ↦ (rvX₁ ω, rvX₂ ω)) P = 0 :=
    condMutualInfoRVReal_rvQ_rvY_eq_zero pQX₂ pU pX₁ W
  have hnn : 0 ≤ condMutualInfoRVReal rvX₁ rvY (fun ω ↦ (rvQ ω, rvX₂ ω)) P :=
    condMutualInfoRVReal_nonneg (by fun_prop) (by fun_prop) (by fun_prop)
  have hswap : mutualInfoRV (fun ω ↦ (rvX₁ ω, rvQ ω, rvX₂ ω)) rvY P =
      mutualInfoRV (fun ω ↦ (rvQ ω, rvX₁ ω, rvX₂ ω)) rvY P :=
    mutualInfoRV_eq_of_mutual_comp (by fun_prop) (by fun_prop) (by fun_prop)
      (fun z ↦ (z.2.1, z.1, z.2.2)) (fun z ↦ (z.2.1, z.1, z.2.2))
      (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hswap] at h1; linarith

/-- **Appendix B Eq. (67) Markov Chain** ($(Q_j, U_j, Y_{2,j}) \to (X_{1,j}, X_{2,j}) \to Y_j$,
line 1043): under `subchannelJointMeasure`,
$I(U_j; Y_j \mid X_{1,j}, X_{2,j}, Q_j, Y_{2,j}) = 0$. -/
theorem condMutualInfoRVReal_rvU_rvY_given_rvX₁_eq_zero
    {Q U X₁ X₂ Y Y₂ : Type*} [Fintype Q] [Fintype U] [Fintype X₁] [Fintype X₂]
    [Fintype Y] [Fintype Y₂] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₁ ω, rvX₂ ω, rvQ ω, rvY₂ ω))
      (subchannelJointMeasure pQX₂ pU pX₁ W) = 0 := by
  classical
  refine condMutualInfoRVReal_eq_zero_of_factor measurable_rvU measurable_rvY (by fun_prop)
    (fun ⟨u, x₁, x₂, q, _⟩ ↦ (pQX₂ (q, x₂)).toReal * (pU q u).toReal * (pX₁ u x₁).toReal)
    (fun ⟨y, x₁, x₂, _, y₂⟩ ↦ (W (x₁, x₂) (y, y₂)).toReal)
    fun u y ⟨x₁, x₂, q, y₂⟩ ↦ ?_
  rw [subchannelJointMeasure_real_slice pQX₂ pU pX₁ W q x₂ _
    (fun u' ↦ u' = u) (fun x₁' ↦ x₁' = x₁) (fun y' ↦ y' = y) (fun y₂' ↦ y₂' = y₂)
    (fun _ ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      tauto)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Appendix B Eqs. (61)–(62) Degraded-Destination Markov Chain**: if subchannel $W$ satisfies
`IsCondDegradedDest W` ($j \in \bar{\mathcal{A}}$), then
$(Q_j, U_j) \to (X_{1,j}, X_{2,j}) \to (Y_{2,j}, X_{2,j}) \to Y_j$ holds, so
$I(Q_j, U_j; Y_j \mid X_{2,j}, Y_{2,j}) = 0$. -/
theorem condMutualInfoRVReal_eq_zero_of_isCondDegradedDest
    {Q U X₁ X₂ Y Y₂ : Type*} [Fintype Q] [Fintype U] [Finite X₁] [Fintype X₂]
    [Fintype Y] [Fintype Y₂] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    {W : (X₁ × X₂ → PMF (Y × Y₂))} (hdeg : IsCondDegradedDest W) :
    condMutualInfoRVReal (fun ω ↦ (rvQ ω, rvU ω)) rvY (fun ω ↦ (rvX₂ ω, rvY₂ ω))
      (subchannelJointMeasure pQX₂ pU pX₁ W) = 0 := by
  classical
  cases nonempty_fintype X₁
  obtain ⟨D₁, hD₁⟩ := hdeg
  refine condMutualInfoRVReal_eq_zero_of_factor (by fun_prop) measurable_rvY (by fun_prop)
    (fun ⟨⟨q, u⟩, x₂, y₂⟩ ↦ ∑ x₁ : X₁,
      (pQX₂ (q, x₂)).toReal * (pU q u).toReal * (pX₁ u x₁).toReal *
        (user2Channel W (x₁, x₂) y₂).toReal)
    (fun ⟨y, x₂, y₂⟩ ↦ (D₁ (y₂, x₂) y).toReal)
    fun ⟨q, u⟩ y ⟨x₂, y₂⟩ ↦ ?_
  rw [subchannelJointMeasure_real_slice pQX₂ pU pX₁ W q x₂ _
    (fun u' ↦ u' = u) (fun _ ↦ True) (fun y' ↦ y' = y) (fun y₂' ↦ y₂' = y₂)
    (fun _ ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      tauto)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hD₁, ENNReal.toReal_mul,
    Finset.sum_mul, mul_assoc]

/-- **Appendix B Eqs. (63) & (66) Degraded-User-2 Markov Chain**: if subchannel $W$ satisfies
`IsCondDegradedUser2 W` ($j \in \mathcal{A}$), then
$(Q_j, U_j, X_{1,j}) \to (Y_j, X_{2,j}) \to Y_{2,j}$ holds, so
$I(X_{1,j}; Y_{2,j} \mid Y_j, X_{2,j}, Q_j) = 0$. -/
theorem condMutualInfoRVReal_eq_zero_of_isCondDegradedUser2
    {Q U X₁ X₂ Y Y₂ : Type*} [Fintype Q] [Finite U] [Fintype X₁] [Fintype X₂]
    [Fintype Y] [Fintype Y₂] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    {W : (X₁ × X₂ → PMF (Y × Y₂))} (hdeg : IsCondDegradedUser2 W) :
    condMutualInfoRVReal rvX₁ rvY₂ (fun ω ↦ (rvY ω, rvX₂ ω, rvQ ω))
      (subchannelJointMeasure pQX₂ pU pX₁ W) = 0 := by
  classical
  cases nonempty_fintype U
  obtain ⟨D₂, hD₂⟩ := hdeg
  refine condMutualInfoRVReal_eq_zero_of_factor measurable_rvX₁ measurable_rvY₂ (by fun_prop)
    (fun ⟨x₁, y, x₂, q⟩ ↦ ∑ u : U,
      (pQX₂ (q, x₂)).toReal * (pU q u).toReal * (pX₁ u x₁).toReal *
        (destChannel W (x₁, x₂) y).toReal)
    (fun ⟨y₂, y, x₂, _⟩ ↦ (D₂ (y, x₂) y₂).toReal)
    fun x₁ y₂ ⟨y, x₂, q⟩ ↦ ?_
  rw [subchannelJointMeasure_real_slice pQX₂ pU pX₁ W q x₂ _
    (fun _ ↦ True) (fun x₁' ↦ x₁' = x₁) (fun y' ↦ y' = y) (fun y₂' ↦ y₂' = y₂)
    (fun _ ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      tauto)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hD₂, ENNReal.toReal_mul,
    Finset.sum_mul, mul_assoc]

end MarkovChains

/-! ### Section II.C & Appendix B: Degraded Secrecy Capacity Region & Theorem 2 -/

section DegradedSecrecyCapacityRegion

/-- General conditional mutual information difference bound used in Appendix B Eqs. (61) and (64):
$I(U; Y \mid Z) - I(U; Y_2 \mid Z) \le I(U; Y \mid Y_2, Z)$. -/
theorem condMutualInfoRVReal_sub_le_cond
    {Ω U Y Y₂ Z : Type*} [MeasurableSpace Ω] [Fintype U] [Fintype Y] [Fintype Y₂] [Fintype Z]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {u : Ω → U} {y : Ω → Y} {y₂ : Ω → Y₂} {z : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hu : AEMeasurable u P) (hy : AEMeasurable y P)
    (hy₂ : AEMeasurable y₂ P) (hz : AEMeasurable z P) :
    condMutualInfoRVReal u y z P - condMutualInfoRVReal u y₂ z P ≤
      condMutualInfoRVReal u y (fun ω ↦ (y₂ ω, z ω)) P := by
  have h1 := condMutualInfoRVReal_prod_right hu hy hy₂ hz
  have h2 := condMutualInfoRVReal_prod_right hu hy₂ hy hz
  have h3 : condMutualInfoRVReal u (fun ω ↦ (y ω, y₂ ω)) z P =
      condMutualInfoRVReal u (fun ω ↦ (y₂ ω, y ω)) z P := by
    rw [condMutualInfoRVReal_eq_cond_sub hu (hy.prodMk hy₂) hz,
      condMutualInfoRVReal_eq_cond_sub hu (hy₂.prodMk hy) hz,
      condEntropyRVReal_eq_of_mutual_comp hu ((hy.prodMk hy₂).prodMk hz)
        ((hy₂.prodMk hy).prodMk hz) (fun w ↦ (w.1.swap, w.2)) (fun w ↦ (w.1.swap, w.2))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have hnn : 0 ≤ condMutualInfoRVReal u y₂ (fun ω ↦ (y ω, z ω)) P :=
    condMutualInfoRVReal_nonneg hu hy₂ (hy.prodMk hz)
  linarith

/-- **Appendix B Eq. (61) Bound for $j \in \bar{\mathcal{A}}$**: if subchannel $W$ satisfies
`IsCondDegradedDest W`, then
$I(U_j; Y_j \mid X_{2,j}, Q_j) - I(U_j; Y_{2,j} \mid X_{2,j}, Q_j) \le 0$. -/
theorem subchannelSecrecyRate_nonpos_of_isCondDegradedDest
    {Q U X₁ X₂ Y Y₂ : Type*} [Fintype Q] [Fintype U] [Finite X₁] [Fintype X₂]
    [Fintype Y] [Fintype Y₂] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    {W : (X₁ × X₂ → PMF (Y × Y₂))} (hdeg : IsCondDegradedDest W) :
    subchannelSecrecyRate pQX₂ pU pX₁ W ≤ 0 := by
  let P := subchannelJointMeasure pQX₂ pU pX₁ W
  rw [subchannelSecrecyRate_def]
  have hstep1 := condMutualInfoRVReal_sub_le_cond (P := P)
    (u := rvU) (y := rvY) (y₂ := rvY₂) (z := fun ω ↦ (rvX₂ ω, rvQ ω))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h0 := condMutualInfoRVReal_eq_zero_of_isCondDegradedDest pQX₂ pU pX₁ hdeg
  have hchain : condMutualInfoRVReal (fun ω ↦ (rvQ ω, rvU ω)) rvY (fun ω ↦ (rvX₂ ω, rvY₂ ω)) P =
      condMutualInfoRVReal rvQ rvY (fun ω ↦ (rvX₂ ω, rvY₂ ω)) P +
        condMutualInfoRVReal rvU rvY (fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω)) P := by
    rw [condMutualInfoRVReal_comm (by fun_prop) (by fun_prop) (by fun_prop)]
    have hsw : condMutualInfoRVReal rvY (fun ω ↦ (rvU ω, rvQ ω)) (fun ω ↦ (rvX₂ ω, rvY₂ ω)) P =
        condMutualInfoRVReal rvY (fun ω ↦ (rvQ ω, rvU ω)) (fun ω ↦ (rvX₂ ω, rvY₂ ω)) P := by
      rw [condMutualInfoRVReal_eq_cond_sub (by fun_prop) (by fun_prop) (by fun_prop),
        condMutualInfoRVReal_eq_cond_sub (by fun_prop) (by fun_prop) (by fun_prop)]
      have heq : condEntropyRVReal rvY (fun ω ↦ ((rvU ω, rvQ ω), rvX₂ ω, rvY₂ ω)) P =
          condEntropyRVReal rvY (fun ω ↦ ((rvQ ω, rvU ω), rvX₂ ω, rvY₂ ω)) P :=
        condEntropyRVReal_eq_of_mutual_comp (P := P) (U := rvY) (by fun_prop)
          (by fun_prop) (by fun_prop)
          (fun z : (U × Q) × X₂ × Y₂ ↦ (z.1.swap, z.2))
          (fun z : (Q × U) × X₂ × Y₂ ↦ (z.1.swap, z.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [heq]
    have hreord : condMutualInfoRVReal rvY rvU (fun ω ↦ (rvQ ω, rvX₂ ω, rvY₂ ω)) P =
        condMutualInfoRVReal rvY rvU (fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω)) P :=
      condMutualInfoRVReal_eq_of_mutual_comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (fun z : Q × X₂ × Y₂ ↦ (z.2.2, z.2.1, z.1))
        (fun z : Y₂ × X₂ × Q ↦ (z.2.2, z.2.1, z.1)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [← hsw, condMutualInfoRVReal_prod_right (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop), hreord,
      condMutualInfoRVReal_comm (by fun_prop) (by fun_prop) (by fun_prop),
      condMutualInfoRVReal_comm (P := P) (U := rvY) (V := rvU)
        (by fun_prop) (by fun_prop) (by fun_prop)]
  have hnn : 0 ≤ condMutualInfoRVReal rvQ rvY (fun ω ↦ (rvX₂ ω, rvY₂ ω)) P :=
    condMutualInfoRVReal_nonneg (by fun_prop) (by fun_prop) (by fun_prop)
  linarith

/-- Pushing out the intermediate variable $U_j$ along the composed transition kernel
`fun q ↦ (pU q).bind pX₁` with `PMF.pure` preserves the 5-tuple marginal law of
$(Q_j, X_{1,j}, X_{2,j}, Y_j, Y_{2,j})$. -/
theorem map_five_subchannelJointPMF
    {Q U X₁ X₂ Y Y₂ : Type*} (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    (subchannelJointPMF pQX₂ pU pX₁ W).map
        (fun ω ↦ (ω.1, ω.2.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2)) =
      subchannelJointPMF pQX₂ (fun q ↦ (pU q).bind pX₁) PMF.pure W := by
  rw [subchannelJointPMF_def, subchannelJointPMF_def, PMF.map_bind]
  congr 1; funext qx₂; rw [PMF.map_bind, PMF.bind_bind]
  congr 1; funext u; rw [PMF.map_bind]
  congr 1; funext x₁; rw [PMF.pure_bind, PMF.map_comp]; rfl

/-- Under `subchannelJointMeasure pQX₂ pX₁ PMF.pure W` (where $U_j = X_{1,j}$ a.s.), the
confidential rate `subchannelSecrecyRate pQX₂ pX₁ PMF.pure W` equals
$I(X_{1,j}; Y_j \mid X_{2,j}, Q_j) - I(X_{1,j}; Y_{2,j} \mid X_{2,j}, Q_j)$ under any
6-tuple distribution with composed kernel `pX₁ q = (pU q).bind pX₁_orig`. -/
theorem subchannelSecrecyRate_bind_pure_eq
    {Q U X₁ X₂ Y Y₂ : Type*} [Fintype Q] [Fintype X₁] [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace Q] [MeasurableSpace U] [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    let P := subchannelJointMeasure pQX₂ pU pX₁ W
    subchannelSecrecyRate pQX₂ (fun q ↦ (pU q).bind pX₁) PMF.pure W =
      condMutualInfoRVReal rvX₁ rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) P -
        condMutualInfoRVReal rvX₁ rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) P := by
  intro P
  let Ψ : Q × U × X₁ × X₂ × Y × Y₂ → Q × X₁ × X₁ × X₂ × Y × Y₂ :=
    fun ω ↦ (ω.1, ω.2.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2)
  have hΨ : Measurable Ψ := by fun_prop
  have hP : subchannelJointMeasure pQX₂ (fun q ↦ (pU q).bind pX₁) PMF.pure W = P.map Ψ := by
    rw [subchannelJointMeasure_def, ← map_five_subchannelJointPMF, ← PMF.toMeasure_map _ _ hΨ]; rfl
  rw [subchannelSecrecyRate_def, hP]
  simp only [condMutualInfoRVReal_def, condEntropyRVReal_def]
  rw [Measure.map_map (by fun_prop) hΨ, Measure.map_map (by fun_prop) hΨ,
    Measure.map_map (by fun_prop) hΨ, Measure.map_map (by fun_prop) hΨ,
    Measure.map_map (by fun_prop) hΨ]; rfl

/-- Replacing `(pU, pX₁)` by `((fun q ↦ (pU q).bind pX₁), PMF.pure)` preserves
`subchannelCommonRate` $I(Q_j, X_{2,j}; Y_j)$ and $I(X_{1,j}, X_{2,j}; Y_j)$. -/
theorem subchannelCommonRate_bind_pure_eq
    {Q U X₁ X₂ Y Y₂ : Type*} [MeasurableSpace Q] [MeasurableSpace U] [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelCommonRate pQX₂ (fun q ↦ (pU q).bind pX₁) PMF.pure W =
      subchannelCommonRate pQX₂ pU pX₁ W ∧
    (mutualInfoRV (fun ω ↦ (rvX₁ ω, rvX₂ ω)) rvY
        (subchannelJointMeasure pQX₂ (fun q ↦ (pU q).bind pX₁) PMF.pure W)).toReal =
      (mutualInfoRV (fun ω ↦ (rvX₁ ω, rvX₂ ω)) rvY
        (subchannelJointMeasure pQX₂ pU pX₁ W)).toReal := by
  let P := subchannelJointMeasure pQX₂ pU pX₁ W
  let Ψ : Q × U × X₁ × X₂ × Y × Y₂ → Q × X₁ × X₁ × X₂ × Y × Y₂ :=
    fun ω ↦ (ω.1, ω.2.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2)
  have hΨ : Measurable Ψ := by fun_prop
  have hP : subchannelJointMeasure pQX₂ (fun q ↦ (pU q).bind pX₁) PMF.pure W = P.map Ψ := by
    rw [subchannelJointMeasure_def, ← map_five_subchannelJointPMF, ← PMF.toMeasure_map _ _ hΨ]; rfl
  refine ⟨?_, ?_⟩
  · rw [subchannelCommonRate_def, subchannelCommonRate_def, hP,
      mutualInfoRV_def, mutualInfoRV_def, Measure.map_map (by fun_prop) hΨ]; rfl
  · rw [hP, mutualInfoRV_def, mutualInfoRV_def, Measure.map_map (by fun_prop) hΨ]; rfl

/-- **Appendix B Eqs. (64)–(66) Bound for $j \in \mathcal{A}$**: if subchannel $W$ satisfies
`IsCondDegradedUser2 W`, then
$I(U_j; Y_j \mid X_{2,j}, Q_j) - I(U_j; Y_{2,j} \mid X_{2,j}, Q_j) \le
I(X_{1,j}; Y_j \mid X_{2,j}, Q_j) - I(X_{1,j}; Y_{2,j} \mid X_{2,j}, Q_j)$. -/
theorem subchannelSecrecyRate_le_of_isCondDegradedUser2
    {Q U X₁ X₂ Y Y₂ : Type*} [Fintype Q] [Fintype U] [Fintype X₁] [Fintype X₂]
    [Fintype Y] [Fintype Y₂] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    {W : (X₁ × X₂ → PMF (Y × Y₂))} (hdeg : IsCondDegradedUser2 W) :
    let P := subchannelJointMeasure pQX₂ pU pX₁ W
    subchannelSecrecyRate pQX₂ pU pX₁ W ≤
      condMutualInfoRVReal rvX₁ rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) P -
        condMutualInfoRVReal rvX₁ rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) P := by
  intro P
  rw [subchannelSecrecyRate_def]
  have h53_1 := condMutualInfoRVReal_sub_le_cond (P := P)
    (u := rvU) (y := rvY) (y₂ := rvY₂) (z := fun ω ↦ (rvX₂ ω, rvQ ω))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h53_2 : condMutualInfoRVReal rvU rvY (fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω)) P ≤
      condMutualInfoRVReal rvX₁ rvY (fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω)) P := by
    have hc1 := condMutualInfoRVReal_prod_right (P := P)
      (U := rvY) (Y_rv := rvX₁) (V := rvU) (C := fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have hc2 := condMutualInfoRVReal_prod_right (P := P)
      (U := rvY) (Y_rv := rvU) (V := rvX₁) (C := fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have hsw : condMutualInfoRVReal rvY (fun ω ↦ (rvX₁ ω, rvU ω))
        (fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω)) P =
      condMutualInfoRVReal rvY (fun ω ↦ (rvU ω, rvX₁ ω))
        (fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω)) P := by
      rw [condMutualInfoRVReal_eq_cond_sub (by fun_prop) (by fun_prop) (by fun_prop),
        condMutualInfoRVReal_eq_cond_sub (by fun_prop) (by fun_prop) (by fun_prop)]
      have heq : condEntropyRVReal rvY (fun ω ↦ ((rvX₁ ω, rvU ω), rvY₂ ω, rvX₂ ω, rvQ ω)) P =
          condEntropyRVReal rvY (fun ω ↦ ((rvU ω, rvX₁ ω), rvY₂ ω, rvX₂ ω, rvQ ω)) P :=
        condEntropyRVReal_eq_of_mutual_comp (P := P) (U := rvY) (by fun_prop)
          (by fun_prop) (by fun_prop)
          (fun z : (X₁ × U) × Y₂ × X₂ × Q ↦ (z.1.swap, z.2))
          (fun z : (U × X₁) × Y₂ × X₂ × Q ↦ (z.1.swap, z.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [heq]
    have h0 : condMutualInfoRVReal rvY rvU
        (fun ω ↦ (rvX₁ ω, rvY₂ ω, rvX₂ ω, rvQ ω)) P = 0 := by
      rw [condMutualInfoRVReal_comm (by fun_prop) (by fun_prop) (by fun_prop),
        condMutualInfoRVReal_eq_of_mutual_comp (P := P) (U := rvU) (Y_rv := rvY)
          (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
          (fun z : X₁ × Y₂ × X₂ × Q ↦ (z.1, z.2.2.1, z.2.2.2, z.2.1))
          (fun z : X₁ × X₂ × Q × Y₂ ↦ (z.1, z.2.2.2, z.2.1, z.2.2.1))
          (fun _ ↦ rfl) (fun _ ↦ rfl)]
      exact condMutualInfoRVReal_rvU_rvY_given_rvX₁_eq_zero pQX₂ pU pX₁ W
    have hnn : 0 ≤ condMutualInfoRVReal rvY rvX₁ (fun ω ↦ (rvU ω, rvY₂ ω, rvX₂ ω, rvQ ω)) P :=
      condMutualInfoRVReal_nonneg (by fun_prop) (by fun_prop) (by fun_prop)
    have hcU := condMutualInfoRVReal_comm (P := P) (U := rvU) (V := rvY)
      (W := fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω)) (by fun_prop) (by fun_prop) (by fun_prop)
    have hcX₁ := condMutualInfoRVReal_comm (P := P) (U := rvX₁) (V := rvY)
      (W := fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω)) (by fun_prop) (by fun_prop) (by fun_prop)
    linarith
  have h54 := condMutualInfoRVReal_prod_right (P := P)
    (U := rvX₁) (Y_rv := rvY) (V := rvY₂) (C := fun ω ↦ (rvX₂ ω, rvQ ω))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h55_1 := condMutualInfoRVReal_prod_right (P := P)
    (U := rvX₁) (Y_rv := rvY₂) (V := rvY) (C := fun ω ↦ (rvX₂ ω, rvQ ω))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h55_2 : condMutualInfoRVReal rvX₁ (fun ω ↦ (rvY ω, rvY₂ ω))
      (fun ω ↦ (rvX₂ ω, rvQ ω)) P =
    condMutualInfoRVReal rvX₁ (fun ω ↦ (rvY₂ ω, rvY ω)) (fun ω ↦ (rvX₂ ω, rvQ ω)) P := by
    rw [condMutualInfoRVReal_eq_cond_sub (by fun_prop) (by fun_prop) (by fun_prop),
      condMutualInfoRVReal_eq_cond_sub (by fun_prop) (by fun_prop) (by fun_prop)]
    have heq : condEntropyRVReal rvX₁ (fun ω ↦ ((rvY ω, rvY₂ ω), rvX₂ ω, rvQ ω)) P =
        condEntropyRVReal rvX₁ (fun ω ↦ ((rvY₂ ω, rvY ω), rvX₂ ω, rvQ ω)) P :=
      condEntropyRVReal_eq_of_mutual_comp (P := P) (U := rvX₁) (by fun_prop)
        (by fun_prop) (by fun_prop)
        (fun z : (Y × Y₂) × X₂ × Q ↦ (z.1.swap, z.2))
        (fun z : (Y₂ × Y) × X₂ × Q ↦ (z.1.swap, z.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [heq]
  have h0_deg := condMutualInfoRVReal_eq_zero_of_isCondDegradedUser2 pQX₂ pU pX₁ hdeg
  linarith

universe u in
/-- The degraded parallel CMAC-CM secrecy capacity region $\mathcal{C}_s^{[\mathrm{D}]}$
(**Theorem 2**, Section II.C, Eq. (7)) for subchannel partition
$\mathcal{A} \subseteq \mathrm{Fin}\,L$ and complement $\bar{\mathcal{A}} = \mathcal{A}^c$. -/
def degradedSecrecyCapacityRegion {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Fintype (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSpace (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSpace (Y₂ j)]
    (A : Finset (Fin L))
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
    ∃ (Q : Fin L → Type u) (_ : ∀ j, Fintype (Q j))
      (_ : ∀ j, MeasurableSpace (Q j)) (_ : ∀ j, MeasurableSingletonClass (Q j))
      (pQX₂ : ∀ j, PMF (Q j × X₂ j)) (pX₁ : ∀ j, Q j → PMF (X₁ j)),
      R.2 ≤ ∑ j ∈ A, subchannelSecrecyRate (pQX₂ j) (pX₁ j) PMF.pure (W j) ∧
      R.1 ≤ (∑ j ∈ A, subchannelCommonRate (pQX₂ j) (pX₁ j) PMF.pure (W j)) +
        ∑ j ∈ Aᶜ, (mutualInfoRV (fun ω ↦ (rvX₁ ω, rvX₂ ω)) rvY
          (subchannelJointMeasure (pQX₂ j) (pX₁ j) PMF.pure (W j))).toReal}

/-- Setting $Q_j = U_j = X_{1,j}$ with `pU = PMF.pure` and `pX₁ = PMF.pure` (Appendix B Eq. 56
for $j \in \bar{\mathcal{A}}$) yields zero subchannel secrecy rate. -/
theorem subchannelSecrecyRate_pure_pure_eq_zero
    {X₁ X₂ Y Y₂ : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pX₁X₂ : PMF (X₁ × X₂)) (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelSecrecyRate pX₁X₂ PMF.pure PMF.pure W = 0 := by
  classical
  let P := subchannelJointMeasure pX₁X₂ PMF.pure PMF.pure W
  have hY0 : condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) P = 0 := by
    refine condMutualInfoRVReal_eq_zero_of_factor measurable_rvU measurable_rvY (by fun_prop)
      (fun ⟨u, _, q⟩ ↦ ((PMF.pure q : PMF X₁) u).toReal)
      (fun ⟨y, x₂, q⟩ ↦ ∑ x₁ : X₁, ∑ y₂ : Y₂,
        (pX₁X₂ (q, x₂)).toReal * ((PMF.pure q : PMF X₁) x₁).toReal * (W (x₁, x₂) (y, y₂)).toReal)
      fun u y ⟨x₂, q⟩ ↦ ?_
    rw [subchannelJointMeasure_real_slice pX₁X₂ PMF.pure PMF.pure W q x₂ _
      (fun u' ↦ u' = u) (fun _ ↦ True) (fun y' ↦ y' = y) (fun _ ↦ True)
      (fun _ ↦ by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
        tauto)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h : u = q
    · subst h; simp
    · simp [PMF.pure_apply, h]
  have hY₂0 : condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) P = 0 := by
    refine condMutualInfoRVReal_eq_zero_of_factor measurable_rvU measurable_rvY₂ (by fun_prop)
      (fun ⟨u, _, q⟩ ↦ ((PMF.pure q : PMF X₁) u).toReal)
      (fun ⟨y₂, x₂, q⟩ ↦ ∑ x₁ : X₁, ∑ y : Y,
        (pX₁X₂ (q, x₂)).toReal * ((PMF.pure q : PMF X₁) x₁).toReal * (W (x₁, x₂) (y, y₂)).toReal)
      fun u y₂ ⟨x₂, q⟩ ↦ ?_
    rw [subchannelJointMeasure_real_slice pX₁X₂ PMF.pure PMF.pure W q x₂ _
      (fun u' ↦ u' = u) (fun _ ↦ True) (fun _ ↦ True) (fun y₂' ↦ y₂' = y₂)
      (fun _ ↦ by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
        tauto)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h : u = q
    · subst h; simp
    · simp [PMF.pure_apply, h]
  rw [subchannelSecrecyRate_def, hY0, hY₂0, sub_self]

/-- Marginalizing $Q_j$ out of $(Q_j, X_{1,j}, X_{2,j})$ to form `pX₁X₂` and setting
$Q'_j = U'_j = X_{1,j}$ (Appendix B Eq. 56 for $j \in \bar{\mathcal{A}}$) yields
`subchannelCommonRate pX₁X₂ PMF.pure PMF.pure W = I(X_{1,j}, X_{2,j}; Y_j)`. -/
theorem subchannelCommonRate_marginal_pure_eq
    {Q X₁ X₂ Y Y₂ : Type*} [MeasurableSpace Q] [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]
    (pQX₂ : PMF (Q × X₂)) (pX₁ : Q → PMF X₁) (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    let pX₁X₂ : PMF (X₁ × X₂) :=
      pQX₂.bind fun qx₂ ↦ (pX₁ qx₂.1).map fun x₁ ↦ (x₁, qx₂.2)
    subchannelCommonRate pX₁X₂ PMF.pure PMF.pure W =
      (mutualInfoRV (fun ω ↦ (rvX₁ ω, rvX₂ ω)) rvY
        (subchannelJointMeasure pQX₂ pX₁ PMF.pure W)).toReal := by
  intro pX₁X₂
  let Θ : Q × X₁ × X₁ × X₂ × Y × Y₂ → X₁ × X₁ × X₁ × X₂ × Y × Y₂ :=
    fun ω ↦ (ω.2.2.1, ω.2.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2)
  have hΘ : Measurable Θ := by fun_prop
  have hpmf : subchannelJointPMF pX₁X₂ PMF.pure PMF.pure W =
      (subchannelJointPMF pQX₂ pX₁ PMF.pure W).map Θ := by
    rw [subchannelJointPMF_def, subchannelJointPMF_def, PMF.bind_bind, PMF.map_bind]
    congr 1; funext qx₂; rw [PMF.bind_map, PMF.map_bind]
    congr 1; funext x₁; dsimp only [Function.comp_apply]
    rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_bind, PMF.map_comp]; rfl
  rw [subchannelCommonRate_def, subchannelJointMeasure_def, hpmf,
    ← PMF.toMeasure_map _ _ hΘ, mutualInfoRV_def, mutualInfoRV_def,
    Measure.map_map (by fun_prop) hΘ, subchannelJointMeasure_def]; rfl

universe u in
private structure SubchannelAuxBundle (X₁ X₂ : Type u) where
  Q : Type u
  U : Type u
  instFQ : Fintype Q
  instFU : Fintype U
  instMQ : MeasurableSpace Q
  instSQ : @MeasurableSingletonClass Q instMQ
  instMU : MeasurableSpace U
  instSU : @MeasurableSingletonClass U instMU
  pQX₂ : PMF (Q × X₂)
  pU : Q → PMF U
  pX₁ : U → PMF X₁

universe u in
/-- **Appendix B Achievability** (Eq. 56, lines 980–984): setting $U_j = X_{1,j}$ for
$j \in \mathcal{A}$ and $Q_j = U_j = X_{1,j}$ for $j \in \bar{\mathcal{A}}$ embeds
$\mathcal{C}_s^{[\mathrm{D}]}$ into $\mathcal{C}_s^{[\mathrm{P}]}$. -/
theorem degradedSecrecyCapacityRegion_subset_parallel
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Fintype (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSingletonClass (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (A : Finset (Fin L))
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    degradedSecrecyCapacityRegion A W ⊆ parallelSecrecyCapacityRegion W := by
  rintro R ⟨hR₀, hR₁, Q, hFQ, hMQ, hSQ, pQX₂, pX₁, h2, h1⟩
  let pX₁X₂ (j : Fin L) : PMF (X₁ j × X₂ j) :=
    (pQX₂ j).bind fun qx₂ ↦ (pX₁ j qx₂.1).map fun x₁ ↦ (x₁, qx₂.2)
  let cfgIn (j : Fin L) : SubchannelAuxBundle (X₁ j) (X₂ j) :=
    ⟨Q j, X₁ j, hFQ j, inferInstance, hMQ j, hSQ j, inferInstance, inferInstance,
      pQX₂ j, pX₁ j, PMF.pure⟩
  let cfgOut (j : Fin L) : SubchannelAuxBundle (X₁ j) (X₂ j) :=
    ⟨X₁ j, X₁ j, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, pX₁X₂ j, PMF.pure, PMF.pure⟩
  let cfg (j : Fin L) : SubchannelAuxBundle (X₁ j) (X₂ j) :=
    if j ∈ A then cfgIn j else cfgOut j
  let secRate (j : Fin L) (c : SubchannelAuxBundle (X₁ j) (X₂ j)) : ℝ :=
    @subchannelSecrecyRate c.Q c.U (X₁ j) (X₂ j) (Y j) (Y₂ j)
      c.instMQ c.instMU inferInstance inferInstance inferInstance inferInstance
      c.instFQ c.instFU inferInstance inferInstance inferInstance
      c.pQX₂ c.pU c.pX₁ (W j)
  let comRate (j : Fin L) (c : SubchannelAuxBundle (X₁ j) (X₂ j)) : ℝ :=
    @subchannelCommonRate c.Q c.U (X₁ j) (X₂ j) (Y j) (Y₂ j)
      c.instMQ c.instMU inferInstance inferInstance inferInstance inferInstance
      c.pQX₂ c.pU c.pX₁ (W j)
  refine ⟨hR₀, hR₁, fun j ↦ (cfg j).Q, fun j ↦ (cfg j).U,
    fun j ↦ (cfg j).instFQ, fun j ↦ (cfg j).instFU,
    fun j ↦ (cfg j).instMQ, fun j ↦ (cfg j).instSQ,
    fun j ↦ (cfg j).instMU, fun j ↦ (cfg j).instSU,
    fun j ↦ (cfg j).pQX₂, fun j ↦ (cfg j).pU, fun j ↦ (cfg j).pX₁, ?_, ?_⟩
  · change R.2 ≤ ∑ j : Fin L, secRate j (cfg j)
    rw [← Finset.sum_add_sum_compl A]
    have hA : (∑ j ∈ A, secRate j (cfg j)) =
        ∑ j ∈ A, subchannelSecrecyRate (pQX₂ j) (pX₁ j) PMF.pure (W j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [cfg, secRate, cfgIn, hj]
    have hAc : (∑ j ∈ Aᶜ, secRate j (cfg j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjnot : j ∉ A := Finset.mem_compl.mp hj
        simp only [cfg, hjnot, ↓reduceIte]
        exact subchannelSecrecyRate_pure_pure_eq_zero (pX₁X₂ j) (W j)
    rw [hA, hAc, add_zero]; exact h2
  · change R.1 ≤ ∑ j : Fin L, comRate j (cfg j)
    rw [← Finset.sum_add_sum_compl A]
    have hA : (∑ j ∈ A, comRate j (cfg j)) =
        ∑ j ∈ A, subchannelCommonRate (pQX₂ j) (pX₁ j) PMF.pure (W j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [cfg, comRate, cfgIn, hj]
    have hAc : (∑ j ∈ Aᶜ, comRate j (cfg j)) =
        ∑ j ∈ Aᶜ, (mutualInfoRV (fun ω ↦ (rvX₁ ω, rvX₂ ω)) rvY
          (subchannelJointMeasure (pQX₂ j) (pX₁ j) PMF.pure (W j))).toReal :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjnot : j ∉ A := Finset.mem_compl.mp hj
        simp only [cfg, hjnot, ↓reduceIte]
        exact subchannelCommonRate_marginal_pure_eq (pQX₂ j) (pX₁ j) (W j)
    rw [hA, hAc]; exact h1

universe u in
/-- **Appendix B Converse** (Eqs. 57–66, lines 986–1049): if every subchannel $j \in \mathcal{A}$
satisfies `IsCondDegradedUser2 (W j)` and every subchannel $j \in \mathcal{A}^c$ satisfies
`IsCondDegradedDest (W j)`, then $\mathcal{C}_s^{[\mathrm{P}]} \subseteq
\mathcal{C}_s^{[\mathrm{D}]}$. -/
theorem parallelSecrecyCapacityRegion_subset_degraded
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Fintype (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSingletonClass (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (A : Finset (Fin L))
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j)))
    (hA : ∀ j ∈ A, IsCondDegradedUser2 (W j))
    (hAc : ∀ j ∈ Aᶜ, IsCondDegradedDest (W j)) :
    parallelSecrecyCapacityRegion W ⊆ degradedSecrecyCapacityRegion A W := by
  rintro R ⟨hR₀, hR₁, Q, U, hFQ, hFU, hMQ, hSQ, hMU, hSU, pQX₂, pU, pX₁, h2, h1⟩
  refine ⟨hR₀, hR₁, Q, hFQ, hMQ, hSQ, pQX₂, fun j q ↦ (pU j q).bind (pX₁ j), ?_, ?_⟩
  · calc R.2
        ≤ ∑ j : Fin L, subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j) := h2
      _ = (∑ j ∈ A, subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j)) +
            ∑ j ∈ Aᶜ, subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j) :=
          (Finset.sum_add_sum_compl A _).symm
      _ ≤ (∑ j ∈ A, subchannelSecrecyRate (pQX₂ j) (fun q ↦ (pU j q).bind (pX₁ j))
            PMF.pure (W j)) + 0 := by
          refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_)
            (Finset.sum_nonpos fun j hj ↦
              subchannelSecrecyRate_nonpos_of_isCondDegradedDest (pQX₂ j) (pU j) (pX₁ j)
                (hAc j hj))
          rw [subchannelSecrecyRate_bind_pure_eq]
          exact subchannelSecrecyRate_le_of_isCondDegradedUser2 (pQX₂ j) (pU j) (pX₁ j)
            (hA j hj)
      _ = ∑ j ∈ A, subchannelSecrecyRate (pQX₂ j) (fun q ↦ (pU j q).bind (pX₁ j))
            PMF.pure (W j) := add_zero _
  · calc R.1
        ≤ ∑ j : Fin L, subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j) := h1
      _ = (∑ j ∈ A, subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j)) +
            ∑ j ∈ Aᶜ, subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j) :=
          (Finset.sum_add_sum_compl A _).symm
      _ ≤ (∑ j ∈ A, subchannelCommonRate (pQX₂ j) (fun q ↦ (pU j q).bind (pX₁ j))
            PMF.pure (W j)) +
          ∑ j ∈ Aᶜ, (mutualInfoRV (fun ω ↦ (rvX₁ ω, rvX₂ ω)) rvY
            (subchannelJointMeasure (pQX₂ j) (fun q ↦ (pU j q).bind (pX₁ j))
              PMF.pure (W j))).toReal := by
          refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
          · rw [(subchannelCommonRate_bind_pure_eq (pQX₂ j) (pU j) (pX₁ j) (W j)).1]
          · rw [(subchannelCommonRate_bind_pure_eq (pQX₂ j) (pU j) (pX₁ j) (W j)).2]
            exact subchannelCommonRate_le_input_mutualInfo (pQX₂ j) (pU j) (pX₁ j) (W j)

universe u in
/-- **Theorem 2 (Section II.C, Eq. (7))**: for the parallel CMAC-CM with degraded
subchannels ($j \in \mathcal{A}$ satisfying `IsCondDegradedUser2` and $j \in \mathcal{A}^c$
satisfying `IsCondDegradedDest`), the degraded secrecy capacity region
$\mathcal{C}_s^{[\mathrm{D}]}$ equals the parallel secrecy capacity region
$\mathcal{C}_s^{[\mathrm{P}]}$. -/
theorem degradedSecrecyCapacityRegion_eq_parallelSecrecyCapacityRegion
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Fintype (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSingletonClass (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (A : Finset (Fin L))
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j)))
    (hA : ∀ j ∈ A, IsCondDegradedUser2 (W j))
    (hAc : ∀ j ∈ Aᶜ, IsCondDegradedDest (W j)) :
    degradedSecrecyCapacityRegion A W = parallelSecrecyCapacityRegion W :=
  Set.Subset.antisymm (degradedSecrecyCapacityRegion_subset_parallel A W)
    (parallelSecrecyCapacityRegion_subset_degraded A W hA hAc)

end DegradedSecrecyCapacityRegion

/-! ### Non-Degenerate Intended-Domain Witness on `Bool` Alphabets -/

section Witness

/-- Concrete 2-subchannel parallel CMAC-CM on `Bool` alphabets where subchannel `0` has a
noiseless destination link and constant user-2 link (`IsCondDegradedUser2`) and subchannel `1`
has identical noiseless destination and user-2 links (`IsCondDegradedDest`). -/
def witnessDegradedParallelCMAC (j : Fin 2) : Bool × Bool → PMF (Bool × Bool) :=
  if j = 0 then fun x ↦ PMF.pure (x.1, false) else fun x ↦ PMF.pure (x.1, x.1)

/-- Subchannel `0` of `witnessDegradedParallelCMAC` satisfies `IsCondDegradedUser2` (Eq. 4). -/
theorem isCondDegradedUser2_witness_zero :
    IsCondDegradedUser2 (witnessDegradedParallelCMAC 0) := by
  refine ⟨fun _ ↦ PMF.pure false, fun x₁ x₂ y y₂ ↦ ?_⟩
  simp only [witnessDegradedParallelCMAC, ↓reduceIte, destChannel_def, PMF.pure_map,
    PMF.pure_apply]
  by_cases hy : y = x₁ <;> by_cases hy₂ : y₂ = false <;> simp [hy, hy₂]

/-- Subchannel `1` of `witnessDegradedParallelCMAC` satisfies `IsCondDegradedDest` (Eq. 5). -/
theorem isCondDegradedDest_witness_one :
    IsCondDegradedDest (witnessDegradedParallelCMAC 1) := by
  refine ⟨fun z ↦ PMF.pure z.1, fun x₁ x₂ y y₂ ↦ ?_⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [witnessDegradedParallelCMAC, h10, ↓reduceIte, user2Channel_def, PMF.pure_map,
    PMF.pure_apply]
  by_cases hy₂ : y₂ = x₁ <;> by_cases hy : y = y₂ <;> simp [hy, hy₂]

/-- **Intended-domain non-vacuity witness for Theorems 1 and 2**: `witnessDegradedParallelCMAC`
satisfies the conditional degradedness hypotheses of Theorem 2 on $\mathcal{A} = \{0\}$ and
$\bar{\mathcal{A}} = \{1\}$ and achieves the strictly positive rate pair
$(R_0, R_1) = (\log 2, \log 2) \in \mathcal{C}_s^{[\mathrm{D}]} =
\mathcal{C}_s^{[\mathrm{P}]}$. -/
theorem exists_bool_degraded_cmac_pos_rates :
    let A : Finset (Fin 2) := {0}
    (∀ j ∈ A, IsCondDegradedUser2 (witnessDegradedParallelCMAC j)) ∧
    (∀ j ∈ Aᶜ, IsCondDegradedDest (witnessDegradedParallelCMAC j)) ∧
    degradedSecrecyCapacityRegion A witnessDegradedParallelCMAC =
      parallelSecrecyCapacityRegion witnessDegradedParallelCMAC ∧
    0 < Real.log 2 ∧
    (Real.log 2, Real.log 2) ∈ degradedSecrecyCapacityRegion A witnessDegradedParallelCMAC := by
  intro A
  have hA : ∀ j ∈ A, IsCondDegradedUser2 (witnessDegradedParallelCMAC j) := fun j hj ↦ by
    rw [Finset.mem_singleton.mp hj]; exact isCondDegradedUser2_witness_zero
  have hAc : ∀ j ∈ Aᶜ, IsCondDegradedDest (witnessDegradedParallelCMAC j) := fun j hj ↦ by
    have hj1 : j = 1 := by revert hj; fin_cases j <;> decide
    rw [hj1]; exact isCondDegradedDest_witness_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hA, hAc, degradedSecrecyCapacityRegion_eq_parallelSecrecyCapacityRegion A _ hA hAc,
    hlog2, hlog2.le, hlog2.le, ?_⟩
  refine ⟨fun _ ↦ Bool, inferInstance, inferInstance, inferInstance,
    fun _ ↦ PMF.pure (false, false), fun _ _ ↦ PMF.uniformFintype Bool, ?_, ?_⟩
  · rw [Finset.sum_singleton]
    let P₀ := subchannelJointMeasure (PMF.pure (false, false))
      (fun _ : Bool ↦ PMF.uniformFintype Bool) PMF.pure (witnessDegradedParallelCMAC 0)
    let ι₀ : Bool → Bool × Bool × Bool × Bool × Bool × Bool :=
      fun b ↦ (false, b, b, false, b, false)
    have hP₀_pmf : subchannelJointPMF (PMF.pure (false, false))
        (fun _ : Bool ↦ PMF.uniformFintype Bool) PMF.pure (witnessDegradedParallelCMAC 0) =
        (PMF.uniformFintype Bool).map ι₀ := by
      rw [subchannelJointPMF_def, PMF.pure_bind]
      change (PMF.uniformFintype Bool).bind _ = (PMF.uniformFintype Bool).bind (PMF.pure ∘ ι₀)
      congr 1; funext b
      simp only [PMF.pure_bind, witnessDegradedParallelCMAC, ↓reduceIte, PMF.pure_map]; rfl
    have hP₀ : P₀ = (PMF.uniformFintype Bool).toMeasure.map ι₀ := by
      dsimp only [P₀]
      rw [subchannelJointMeasure_def, hP₀_pmf, ← PMF.toMeasure_map _ _ Measurable.of_discrete]
    rw [subchannelSecrecyRate_def]
    change Real.log 2 ≤
      condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) P₀ -
        condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) P₀
    have hc2 : condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) P₀ = 0 := by
      rw [hP₀]
      simp only [condMutualInfoRVReal_def, condEntropyRVReal_def,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      have hdir : condEntropyReal ((PMF.uniformFintype Bool).toMeasure.map
          ((fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω)) ∘ ι₀)) = 0 := by
        have hconst : ((fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω)) ∘ ι₀) =
            fun _ : Bool ↦ (false, false, false) := rfl
        rw [hconst, Measure.map_const, measure_univ, one_smul, condEntropyReal_dirac]
      have heq_ent : condEntropyReal ((PMF.uniformFintype Bool).toMeasure.map
          ((fun ω ↦ ((rvU ω, rvY₂ ω), rvX₂ ω, rvQ ω)) ∘ ι₀)) =
        condEntropyReal ((PMF.uniformFintype Bool).toMeasure.map
          ((fun ω ↦ (rvU ω, rvX₂ ω, rvQ ω)) ∘ ι₀)) := by
        change condEntropyRVReal (fun b : Bool ↦ (b, false)) (fun _ : Bool ↦ (false, false))
            (PMF.uniformFintype Bool).toMeasure =
          condEntropyRVReal id (fun _ : Bool ↦ (false, false)) (PMF.uniformFintype Bool).toMeasure
        rw [condEntropyRVReal_const_right (false, false) Measurable.of_discrete.aemeasurable,
          condEntropyRVReal_const_right (false, false) measurable_id.aemeasurable,
          shannonEntropyRVReal_def, shannonEntropyRVReal_def, Measure.map_id,
          shannonEntropyReal_toMeasure,
          PMF.toMeasure_map _ _ Measurable.of_discrete,
          shannonEntropyReal_toMeasure]
        exact pmfShannonEntropyReal_map_of_injective _ fun a b h ↦ congrArg Prod.fst h
      rw [hdir, heq_ent]; ring
    have hc1 : condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) P₀ = Real.log 2 := by
      rw [hP₀]
      simp only [condMutualInfoRVReal_def, condEntropyRVReal_def,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      have hU : condEntropyReal ((PMF.uniformFintype Bool).toMeasure.map
          ((fun ω ↦ (rvU ω, rvX₂ ω, rvQ ω)) ∘ ι₀)) = Real.log 2 := by
        change condEntropyRVReal id (fun _ : Bool ↦ (false, false))
          (PMF.uniformFintype Bool).toMeasure = Real.log 2
        rw [condEntropyRVReal_const_right (false, false) measurable_id.aemeasurable,
          shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_toMeasure,
          (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
          Fintype.card_bool, Nat.cast_ofNat]
      have hUY : condEntropyReal ((PMF.uniformFintype Bool).toMeasure.map
          ((fun ω ↦ ((rvU ω, rvY ω), rvX₂ ω, rvQ ω)) ∘ ι₀)) = Real.log 2 := by
        change condEntropyRVReal (fun b : Bool ↦ (b, b)) (fun _ : Bool ↦ (false, false))
          (PMF.uniformFintype Bool).toMeasure = Real.log 2
        rw [condEntropyRVReal_const_right (false, false) Measurable.of_discrete.aemeasurable,
          shannonEntropyRVReal_def,
          PMF.toMeasure_map _ _ Measurable.of_discrete,
          shannonEntropyReal_toMeasure,
          pmfShannonEntropyReal_map_of_injective _ (fun a b h ↦ congrArg Prod.fst h),
          (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
          Fintype.card_bool, Nat.cast_ofNat]
      have hY : condEntropyReal ((PMF.uniformFintype Bool).toMeasure.map
          ((fun ω ↦ (rvY ω, rvX₂ ω, rvQ ω)) ∘ ι₀)) = Real.log 2 := hU
      rw [hU, hY, hUY]; ring
    rw [hc1, hc2, sub_zero]
  · have hAc_eq : Aᶜ = ({1} : Finset (Fin 2)) := by decide
    rw [Finset.sum_singleton, hAc_eq, Finset.sum_singleton]
    have h0_nn : 0 ≤ subchannelCommonRate (PMF.pure (false, false))
        (fun _ : Bool ↦ PMF.uniformFintype Bool) PMF.pure (witnessDegradedParallelCMAC 0) := by
      rw [subchannelCommonRate_def]; exact ENNReal.toReal_nonneg
    let P₁ := subchannelJointMeasure (PMF.pure (false, false))
      (fun _ : Bool ↦ PMF.uniformFintype Bool) PMF.pure (witnessDegradedParallelCMAC 1)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    let ι₁ : Bool → Bool × Bool × Bool × Bool × Bool × Bool :=
      fun b ↦ (false, b, b, false, b, b)
    have hP₁_pmf : subchannelJointPMF (PMF.pure (false, false))
        (fun _ : Bool ↦ PMF.uniformFintype Bool) PMF.pure (witnessDegradedParallelCMAC 1) =
        (PMF.uniformFintype Bool).map ι₁ := by
      rw [subchannelJointPMF_def, PMF.pure_bind]
      change (PMF.uniformFintype Bool).bind _ = (PMF.uniformFintype Bool).bind (PMF.pure ∘ ι₁)
      congr 1; funext b
      simp only [PMF.pure_bind, witnessDegradedParallelCMAC, h10, ↓reduceIte, PMF.pure_map]; rfl
    have hP₁ : P₁ = (PMF.uniformFintype Bool).toMeasure.map ι₁ := by
      dsimp only [P₁]
      rw [subchannelJointMeasure_def, hP₁_pmf, ← PMF.toMeasure_map _ _ Measurable.of_discrete]
    have hmi1 : (mutualInfoRV (fun ω ↦ (rvX₁ ω, rvX₂ ω)) rvY P₁).toReal = Real.log 2 := by
      rw [mutualInfoRV_comm (by fun_prop) (by fun_prop),
        toReal_mutualInfoRV_eq_sub_condEntropyRVReal (by fun_prop) (by fun_prop)]
      have hself : condEntropyRVReal rvY (fun ω ↦ (rvX₁ ω, rvX₂ ω)) P₁ = 0 := by
        rw [hP₁, condEntropyRVReal_def,
          Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        change condEntropyRVReal (Prod.fst ∘ fun b : Bool ↦ (b, false))
          (fun b : Bool ↦ (b, false)) (PMF.uniformFintype Bool).toMeasure = 0
        exact condEntropyRVReal_comp_self measurable_fst Measurable.of_discrete.aemeasurable
      have hHY : shannonEntropyRVReal rvY P₁ = Real.log 2 := by
        rw [hP₁, shannonEntropyRVReal_def,
          Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        change shannonEntropyReal ((PMF.uniformFintype Bool).toMeasure.map id) = Real.log 2
        rw [Measure.map_id, shannonEntropyReal_toMeasure,
          (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
          Fintype.card_bool, Nat.cast_ofNat]
      rw [hself, hHY, sub_zero]
    change Real.log 2 ≤ subchannelCommonRate (PMF.pure (false, false))
      (fun _ : Bool ↦ PMF.uniformFintype Bool) PMF.pure (witnessDegradedParallelCMAC 0) +
      (mutualInfoRV (fun ω ↦ (rvX₁ ω, rvX₂ ω)) rvY P₁).toReal
    linarith

end Witness

end Papers.arxiv_0910_4613

end
