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

public import Papers.arxiv_0910_4613.ParallelClosure
public import Papers.arxiv_0910_4613.ParallelOperational

/-!
# Operational Parallel CMAC-CM Converse and Theorems 1 & 2 (Sections II.B–II.C, Apps. A–B)

Formalizes the Appendix A operational converse and exact main operational secrecy capacity region
characterizations for **Theorem 1** (Section II.B & Appendix A) and **Theorem 2**
(Section II.C & Appendix B) of Ruoheng Liu, Yingbin Liang, and H. Vincent Poor,
*"Fading Cognitive Multiple-Access Channels With Confidential Messages"* (`arXiv:0910.4613v1`),
combining `Papers.arxiv_0910_4613.ParallelOperational` and
`Papers.arxiv_0910_4613.ParallelClosure` under standard Lean axioms.

## Main declarations

- `parallelOperationalSecrecyRegion_subset_parallelSecrecyCapacityRegion`: full Appendix A
  operational converse via Fano's inequality, `converse_time_sharing_bound`, time-sharing
  single-letterization, and `isClosed_parallelSecrecyCapacityRegion` (standard Lean axioms).
- `parallelOperationalSecrecyRegion_eq_parallelSecrecyCapacityRegion`: **Theorem 1**
  exact operational characterization (standard Lean axioms).
- `parallelOperationalSecrecyRegion_subset_degradedSecrecyCapacityRegion` and
  `parallelOperationalSecrecyRegion_eq_degradedSecrecyCapacityRegion`:
  **Theorem 2** exact operational characterization for degraded subchannels (standard Lean axioms).
- `log_two_pair_mem_parallelOperational_witness`: operational non-vacuity witness on
  `witnessDegradedParallelCMAC` (standard Lean axioms).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0910_4613

/-! ### Appendix A: Operational Converse (`parallelOperationalSecrecyRegion` ⊆ `closure`) -/

section OperationalConverse

local instance instMeasurableSingletonClassSigma {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] :
    MeasurableSingletonClass (Σ i, α i) :=
  ⟨fun ⟨i, a⟩ ↦ MeasurableSpace.measurableSet_iInf.mpr fun j ↦ by
    classical
    change MeasurableSet (Sigma.mk j ⁻¹' {⟨i, a⟩})
    by_cases h : j = i
    · subst h
      rw [show (Sigma.mk j ⁻¹' ({⟨j, a⟩} : Set (Σ k, α k))) = {a} from by
        ext x; simp]
      exact measurableSet_singleton a
    · rw [show (Sigma.mk j ⁻¹' ({⟨i, a⟩} : Set (Σ k, α k))) = ∅ from by
        ext x; simp [h]]
      exact MeasurableSet.empty⟩

private lemma pmf_map_const {α β : Type*} (p : PMF α) (b : β) : p.map (fun _ ↦ b) = PMF.pure b := by
  classical
  ext y; rw [PMF.map_apply, PMF.pure_apply]
  by_cases h : y = b
  · subst h; simp [p.tsum_coe]
  · simp [h]

private lemma pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) : p.bind (fun _ ↦ q) = q := by
  ext y; rw [PMF.bind_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma pmf_uniformFintype_prod_bind {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype α).bind (fun a ↦ (PMF.uniformFintype β).map (fun b ↦ (a, b))) =
      PMF.uniformFintype (α × β) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  simp only [PMF.uniformFintype_apply, PMF.map_apply,
    show ∀ (a' : α) (b' : β), ((a, b) = (a', b')) ↔ (a = a' ∧ b = b') by simp]
  simp_rw [show ∀ a' : α, (∑' b' : β, if a = a' ∧ b = b' then (Fintype.card β : ℝ≥0∞)⁻¹ else 0) =
      if a = a' then (Fintype.card β : ℝ≥0∞)⁻¹ else 0 from fun a' ↦ by
    by_cases ha : a = a'
    · subst ha; simp
    · simp [ha]]
  simp

private lemma cmacJointPMF_map_w₀ {X₁ X₂ Y Y₂ : Type*} {n M₀ M₁ : ℕ}
    (C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁) (W : X₁ × X₂ → PMF (Y × Y₂))
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
    (C.jointPMF W hM₀ hM₁).map Prod.fst = PMF.uniformFintype (Fin M₀) := by
  let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  rw [CMACBlockCode.jointPMF_def]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const, pmf_bind_const,
    PMF.bind_pure]

private lemma cmacJointPMF_map_w₁ {X₁ X₂ Y Y₂ : Type*} {n M₀ M₁ : ℕ}
    (C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁) (W : X₁ × X₂ → PMF (Y × Y₂))
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
    (C.jointPMF W hM₀ hM₁).map (fun ω ↦ ω.2.1) = PMF.uniformFintype (Fin M₁) := by
  let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  rw [CMACBlockCode.jointPMF_def]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const, pmf_bind_const,
    PMF.bind_pure]

private lemma cmacJointPMF_map_w₀₁ {X₁ X₂ Y Y₂ : Type*} {n M₀ M₁ : ℕ}
    (C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁) (W : X₁ × X₂ → PMF (Y × Y₂))
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
    let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
    (C.jointPMF W hM₀ hM₁).map (fun ω ↦ (ω.1, ω.2.1)) =
      PMF.uniformFintype (Fin M₀ × Fin M₁) := by
  let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  rw [CMACBlockCode.jointPMF_def]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const, pmf_bind_const]
  exact pmf_uniformFintype_prod_bind

private lemma shannonEntropyReal_uniformFintype {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    shannonEntropyReal (PMF.uniformFintype α).toMeasure = Real.log (Fintype.card α) :=
  (shannonEntropyReal_eq_log_card_iff _).2 fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply]

private lemma cmac_fano_condEntropy_le
    {L n M₀ M₁ : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type*}
    [∀ j, Finite (X₁ j)] [∀ j, Finite (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Finite (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSingletonClass (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j)))
    (C : CMACBlockCode (∀ j, X₁ j) (∀ j, X₂ j) (∀ j, Y j) (∀ j, Y₂ j) n M₀ M₁)
    (hn : 0 < n) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2)
    (herr : C.avgBlockError (parallelCMACDiscreteChannel W) hM₀ hM₁ ≤ ε) :
    let P := C.jointMeasure (parallelCMACDiscreteChannel W) hM₀ hM₁
    let K : ℝ := ∑ j : Fin L, Real.log (Fintype.card (Y j) : ℝ)
    condEntropyRVReal (fun ω ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2.1) P ≤
      (n : ℝ) * (2 * ε * K + 2 / (n : ℝ)) := by
  intro P K
  have _ : ∀ j, Fintype (X₁ j) := fun j ↦ Fintype.ofFinite (X₁ j)
  have _ : ∀ j, Fintype (X₂ j) := fun j ↦ Fintype.ofFinite (X₂ j)
  have _ : ∀ j, Fintype (Y₂ j) := fun j ↦ Fintype.ofFinite (Y₂ j)
  let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  obtain ⟨z₀, _⟩ := (C.jointPMF (parallelCMACDiscreteChannel W) hM₀ hM₁).support_nonempty
  have hY_ne : ∀ j : Fin L, Nonempty (Y j) := fun j ↦ ⟨z₀.2.2.2.2.1 ⟨0, hn⟩ j⟩
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun j _ ↦
    Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := Y j)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hcard : 2 ≤ M₀ * M₁
  · have hcard' : 2 ≤ Fintype.card (Fin M₀ × Fin M₁) := by simpa using hcard
    have h2_le : (2 : ℝ) ≤ ((M₀ * M₁ : ℕ) : ℝ) := by exact_mod_cast hcard
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P)
      (U := fun ω ↦ (ω.1, ω.2.1)) (V := fun ω ↦ ω.2.2.2.2.1) (gHat := C.dec) hcard'
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete
    have hlog_card_le : Real.log ((Fintype.card (Fin M₀ × Fin M₁) : ℝ) - 1) ≤
        Real.log ((M₀ * M₁ : ℕ) : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Real.log_le_log (by push_cast at h2_le ⊢; linarith) (by push_cast at h2_le ⊢; linarith)
    have hlog_sub_nn : 0 ≤ Real.log ((Fintype.card (Fin M₀ × Fin M₁) : ℝ) - 1) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Real.log_nonneg (by push_cast at h2_le ⊢; linarith)
    have hpe_le : P.real {ω | C.dec ω.2.2.2.2.1 ≠ (ω.1, ω.2.1)} ≤ ε := by
      rwa [← CMACBlockCode.avgBlockError_def]
    have hcond_le : condEntropyRVReal (fun ω ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2.1) P ≤
        Real.log 2 + ε * Real.log ((M₀ * M₁ : ℕ) : ℝ) := by
      have hmul : P.real {ω | C.dec ω.2.2.2.2.1 ≠ (ω.1, ω.2.1)} *
          Real.log ((Fintype.card (Fin M₀ × Fin M₁) : ℝ) - 1) ≤
          ε * Real.log ((M₀ * M₁ : ℕ) : ℝ) :=
        mul_le_mul hpe_le hlog_card_le hlog_sub_nn hε0
      linarith
    have hH_W : shannonEntropyRVReal (fun ω ↦ (ω.1, ω.2.1)) P = Real.log ((M₀ * M₁ : ℕ) : ℝ) := by
      rw [shannonEntropyRVReal_def]
      have hmap :
          P.map (fun ω ↦ (ω.1, ω.2.1)) = (PMF.uniformFintype (Fin M₀ × Fin M₁)).toMeasure := by
        dsimp only [P]
        rw [CMACBlockCode.jointMeasure_def, PMF.toMeasure_map _ _ Measurable.of_discrete,
          cmacJointPMF_map_w₀₁]
      rw [hmap, shannonEntropyReal_uniformFintype, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
    have hmi_eq : (mutualInfoRV (fun ω ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2.1) P).toReal =
        Real.log ((M₀ * M₁ : ℕ) : ℝ) -
          condEntropyRVReal (fun ω ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2.1) P := by
      rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable, hH_W]
    have hmi_le_Y : (mutualInfoRV (fun ω ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2.1) P).toReal ≤
        (n : ℝ) * K := by
      rw [mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
        toReal_mutualInfoRV_eq_sub_condEntropyRVReal Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable]
      have hHY : shannonEntropyRVReal (fun ω ↦ ω.2.2.2.2.1) P ≤ (n : ℝ) * K := by
        refine (shannonEntropyReal_le_log_card _).trans_eq ?_
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Real.log_pow,
          Nat.cast_prod, Real.log_prod fun j _ ↦ by
            exact_mod_cast (Fintype.card_ne_zero (α := Y j))]
      linarith [condEntropyRVReal_nonneg (fun ω ↦ ω.2.2.2.2.1) (fun ω ↦ (ω.1, ω.2.1)) P]
    have hlogM_nn : 0 ≤ Real.log ((M₀ * M₁ : ℕ) : ℝ) :=
      Real.log_nonneg (by linarith)
    have hlogM_ub : Real.log ((M₀ * M₁ : ℕ) : ℝ) ≤ 2 * (n : ℝ) * K + 2 * Real.log 2 := by
      have h1 : (1 - ε) * Real.log ((M₀ * M₁ : ℕ) : ℝ) ≤ (n : ℝ) * K + Real.log 2 := by linarith
      have h2 : (1 / 2 : ℝ) * Real.log ((M₀ * M₁ : ℕ) : ℝ) ≤
          (1 - ε) * Real.log ((M₀ * M₁ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hlogM_nn
      linarith
    have hlog2_le : Real.log 2 ≤ 1 :=
      (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
        (Real.log_exp 1)
    have h2 : Real.log 2 + ε * (2 * (n : ℝ) * K + 2 * Real.log 2) ≤
        (n : ℝ) * (2 * ε * K + 2 / (n : ℝ)) := by
      have h2a : ε * (2 * (n : ℝ) * K + 2 * Real.log 2) =
          (n : ℝ) * (2 * ε * K) + 2 * ε * Real.log 2 := by ring
      have h2b : (1 + 2 * ε) * Real.log 2 ≤ 2 := by
        nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      have h2c : (n : ℝ) * (2 * ε * K + 2 / (n : ℝ)) = (n : ℝ) * (2 * ε * K) + 2 := by field_simp
      linarith
    have h3 : ε * Real.log ((M₀ * M₁ : ℕ) : ℝ) ≤ ε * (2 * (n : ℝ) * K + 2 * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogM_ub hε0
    linarith
  · have hM01_eq : M₀ = 1 ∧ M₁ = 1 := by
      have hlt : M₀ * M₁ < 2 := Nat.lt_of_not_ge hcard
      have hle1 : M₀ * M₁ ≤ 1 := Nat.lt_succ_iff.mp hlt
      exact ⟨Nat.le_antisymm (le_trans (Nat.le_mul_of_pos_right M₀ hM₁) hle1) hM₀,
        Nat.le_antisymm (le_trans (Nat.le_mul_of_pos_left M₁ hM₀) hle1) hM₁⟩
    rcases hM01_eq with ⟨rfl, rfl⟩
    have hconst : (fun ω : Fin 1 × Fin 1 × (Fin n → ∀ j, X₁ j) × (Fin n → ∀ j, X₂ j) ×
        (Fin n → ∀ j, Y j) × (Fin n → ∀ j, Y₂ j) ↦ (ω.1, ω.2.1)) =
        fun _ ↦ ((0 : Fin 1), (0 : Fin 1)) := by
      funext ω; exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [hconst, condEntropyRVReal_const_left _ Measurable.of_discrete.aemeasurable]
    exact mul_nonneg hn_pos.le (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε0) hK_nn)
      (div_nonneg (by norm_num) hn_pos.le))

private lemma condEntropyRVReal_timeShare
    {n : ℕ} (hn : 0 < n) {Ω α β : Type*} {γ : Fin n → Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β] [∀ i, Fintype (γ i)]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [∀ i, MeasurableSpace (γ i)] [∀ i, MeasurableSingletonClass (γ i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Fin n → Ω → α) (B : Fin n → Ω → β) (C : ∀ i : Fin n, Ω → γ i)
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i)) (hC : ∀ i, Measurable (C i)) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let P_ts : Measure (Fin n × Ω) := (PMF.uniformFintype (Fin n)).toMeasure.prod P
    condEntropyRVReal (fun x : Fin n × Ω ↦ A x.1 x.2)
        (fun x : Fin n × Ω ↦ (B x.1 x.2, (⟨x.1, C x.1 x.2⟩ : Σ i : Fin n, γ i))) P_ts =
      (∑ i : Fin n, condEntropyRVReal (A i) (fun ω ↦ (B i ω, C i ω)) P) / (n : ℝ) := by
  classical
  intro _ P_ts
  have hm_A' : Measurable (fun x : Fin n × Ω ↦ A x.1 x.2) := by
    intro s hs
    have hpre : (fun x : Fin n × Ω ↦ A x.1 x.2) ⁻¹' s =
        ⋃ i : Fin n, ({i} : Set (Fin n)) ×ˢ (A i ⁻¹' s) := by ext ⟨i, ω⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hA i hs)
  have hm_BC' : Measurable
      (fun x : Fin n × Ω ↦ (B x.1 x.2, (⟨x.1, C x.1 x.2⟩ : Σ i : Fin n, γ i))) := by
    intro s hs
    have hs_eq : (fun x : Fin n × Ω ↦ (B x.1 x.2, (⟨x.1, C x.1 x.2⟩ : Σ i : Fin n, γ i))) ⁻¹' s =
        ⋃ i : Fin n, ({i} : Set (Fin n)) ×ˢ
          {ω : Ω | (B i ω, (⟨i, C i ω⟩ : Σ k : Fin n, γ k)) ∈ s} := by ext ⟨i, ω⟩; simp
    rw [hs_eq]
    refine MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod ?_
    change MeasurableSet (((fun p : β × γ i ↦ (p.1, (⟨i, p.2⟩ : Σ k, γ k))) ∘
      fun ω ↦ (B i ω, C i ω)) ⁻¹' s)
    exact ((measurable_of_finite (f := fun p : β × γ i ↦ (p.1, (⟨i, p.2⟩ : Σ k, γ k)))).comp
      ((hB i).prodMk (hC i))) hs
  let e_idx : β × (Σ i : Fin n, γ i) ≃ Σ i : Fin n, β × γ i :=
    { toFun := fun ⟨b, ⟨i, c⟩⟩ ↦ ⟨i, (b, c)⟩
      invFun := fun ⟨i, (b, c)⟩ ↦ (b, ⟨i, c⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, (_, _)⟩ ↦ rfl }
  let ρ := P_ts.map fun x : Fin n × Ω ↦
    (A x.1 x.2, (B x.1 x.2, (⟨x.1, C x.1 x.2⟩ : Σ i : Fin n, γ i)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn_pos.ne'
  have hρ_joint : ∀ (i : Fin n) (a : α) (b : β) (c : γ i),
      ρ.real {(a, (b, ⟨i, c⟩))} =
        (n : ℝ)⁻¹ * (P.map fun ω ↦ (A i ω, (B i ω, C i ω))).real {(a, (b, c))} := by
    intro i a b c
    have hpre1 : (fun x : Fin n × Ω ↦
        (A x.1 x.2, (B x.1 x.2, (⟨x.1, C x.1 x.2⟩ : Σ k : Fin n, γ k)))) ⁻¹' {(a, (b, ⟨i, c⟩))} =
        ({i} : Set (Fin n)) ×ˢ ((fun ω ↦ (A i ω, (B i ω, C i ω))) ⁻¹' {(a, (b, c))}) := by
      ext ⟨k, ω⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod]
      constructor
      · rintro ⟨ha, hb, hsig⟩
        have hk : k = i := congrArg Sigma.fst hsig
        subst hk
        have hc : C k ω = c := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
        exact ⟨rfl, ha, hb, hc⟩
      · rintro ⟨rfl, ha, hb, hc⟩; exact ⟨ha, hb, by simp [hc]⟩
    rw [Measure.real, Measure.real,
      Measure.map_apply (hm_A'.prodMk hm_BC') (measurableSet_singleton _), hpre1,
      Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Measure.map_apply ((hA i).prodMk ((hB i).prodMk (hC i)))
        (measurableSet_singleton _)]
  have hρ_snd : ∀ (i : Fin n) (b : β) (c : γ i),
      ρ.snd.real {(b, ⟨i, c⟩)} =
        (n : ℝ)⁻¹ * (P.map fun ω ↦ (B i ω, C i ω)).real {(b, c)} := by
    intro i b c
    have hmap : ρ.snd = P_ts.map (fun x : Fin n × Ω ↦
        (B x.1 x.2, (⟨x.1, C x.1 x.2⟩ : Σ k : Fin n, γ k))) := by
      rw [Measure.snd, Measure.map_map measurable_snd (hm_A'.prodMk hm_BC')]; rfl
    have hpre2 : (fun x : Fin n × Ω ↦
        (B x.1 x.2, (⟨x.1, C x.1 x.2⟩ : Σ k : Fin n, γ k))) ⁻¹' {(b, ⟨i, c⟩)} =
        ({i} : Set (Fin n)) ×ˢ ((fun ω ↦ (B i ω, C i ω)) ⁻¹' {(b, c)}) := by
      ext ⟨k, ω⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod]
      constructor
      · rintro ⟨hb, hsig⟩
        have hk : k = i := congrArg Sigma.fst hsig
        subst hk
        have hc : C k ω = c := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
        exact ⟨rfl, hb, hc⟩
      · rintro ⟨rfl, hb, hc⟩; exact ⟨hb, by simp [hc]⟩
    rw [hmap, Measure.real, Measure.real,
      Measure.map_apply hm_BC' (measurableSet_singleton _), hpre2,
      Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Measure.map_apply ((hB i).prodMk (hC i)) (measurableSet_singleton _)]
  rw [condEntropyRVReal_def, condEntropyReal_def]
  change (∑ q : β × (Σ i : Fin n, γ i), ∑ a : α,
      ρ.real {(a, q)} * Real.log (ρ.snd.real {q} / ρ.real {(a, q)})) = _
  rw [← e_idx.symm.sum_comp, Fintype.sum_sigma]
  have hsum_i : ∀ i : Fin n,
      (∑ p : β × γ i, ∑ a : α,
        ρ.real {(a, e_idx.symm ⟨i, p⟩)} *
          Real.log (ρ.snd.real {e_idx.symm ⟨i, p⟩} / ρ.real {(a, e_idx.symm ⟨i, p⟩)})) =
        (n : ℝ)⁻¹ * condEntropyRVReal (A i) (fun ω ↦ (B i ω, C i ω)) P := fun i ↦ by
    rw [condEntropyRVReal_def, condEntropyReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨b, c⟩ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [e_idx, Equiv.coe_fn_symm_mk]
    rw [hρ_joint i a b c, hρ_snd i b c, mul_div_mul_left _ _ hn_ne, mul_assoc]
    congr 2
    rw [← Measure.snd_map_prodMk (hA i) ((hB i).prodMk (hC i))]
  simp_rw [hsum_i, ← Finset.mul_sum, div_eq_inv_mul]

private lemma pmf_ts_eval {n : ℕ} (hn : 0 < n) {Ω δ β : Type*}
    (p : PMF Ω) (h : Fin n → Ω → δ) (g : Ω → β) (i : Fin n) (d : δ) (b : β)
    (hiff : ∀ (k : Fin n) (ω : Ω), d = h k ω ↔ k = i ∧ b = g ω) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    (((PMF.uniformFintype (Fin n)).bind fun k ↦ p.map (fun ω ↦ (k, ω))).map
        (fun x ↦ h x.1 x.2)) d = (n : ℝ≥0∞)⁻¹ * (p.map g) b := by
  classical
  intro _
  rw [PMF.map_bind, PMF.bind_apply, tsum_eq_single i]
  · rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_comp, PMF.map_apply, PMF.map_apply]
    congr 1; exact tsum_congr fun ω ↦ by simp [hiff i ω]
  · intro k hk
    rw [PMF.map_comp, PMF.map_apply, tsum_eq_zero_iff.mpr fun ω ↦ ?_, mul_zero]
    simp [hiff k ω, hk]

private lemma code_jointPMF_channel_factor
    {L n M₀ M₁ : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type*}
    [∀ j, Finite (X₁ j)] [∀ j, Finite (X₂ j)] [∀ j, Finite (Y j)] [∀ j, Finite (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j)))
    (C : CMACBlockCode (∀ j, X₁ j) (∀ j, X₂ j) (∀ j, Y j) (∀ j, Y₂ j) n M₀ M₁)
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (j : Fin L) (i : Fin n)
    (q₀ : ({r : Fin n // r.val < i.val} → Y j) ×
      (∀ r : {r : Fin L // r.val < j.val}, Fin n → Y r.1) ×
      ({r : Fin n // i.val + 1 ≤ r.val} → Y₂ j) ×
      (∀ r : {r : Fin L // j.val + 1 ≤ r.val}, Fin n → Y₂ r.1) ×
      (∀ j' : Fin L, Fin n → X₂ j') × Fin M₀)
    (w₁ : Fin M₁) (x₁ : X₁ j) (y : Y j) (y₂ : Y₂ j) :
    let P_pmf := C.jointPMF (parallelCMACDiscreteChannel W) hM₀ hM₁
    let Q_ji := converseAuxQ (fun ω ↦ ω.1) (fun j' i' ω ↦ ω.2.2.2.1 i' j')
      (fun j' i' ω ↦ ω.2.2.2.2.1 i' j') (fun j' i' ω ↦ ω.2.2.2.2.2 i' j') j i
    P_pmf.map (fun ω ↦ (Q_ji ω, ω.2.1, ω.2.2.1 i j, ω.2.2.2.2.1 i j, ω.2.2.2.2.2 i j))
        (q₀, w₁, x₁, y, y₂) =
      P_pmf.map (fun ω ↦ (Q_ji ω, ω.2.1, ω.2.2.1 i j)) (q₀, w₁, x₁) *
        W j (x₁, q₀.2.2.2.2.1 j i) (y, y₂) := by
  classical
  intro P_pmf Q_ji
  have _ : ∀ k, Fintype (X₁ k) := fun k ↦ Fintype.ofFinite (X₁ k)
  have _ : ∀ k, Fintype (X₂ k) := fun k ↦ Fintype.ofFinite (X₂ k)
  have _ : ∀ k, Fintype (Y k) := fun k ↦ Fintype.ofFinite (Y k)
  have _ : ∀ k, Fintype (Y₂ k) := fun k ↦ Fintype.ofFinite (Y₂ k)
  let Ω := Fin M₀ × Fin M₁ × (Fin n → ∀ k, X₁ k) × (Fin n → ∀ k, X₂ k) ×
    (Fin n → ∀ k, Y k) × (Fin n → ∀ k, Y₂ k)
  let upd (ω : Ω) (p : Y j × Y₂ j) : Ω :=
    (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1,
      Function.update ω.2.2.2.2.1 i (Function.update (ω.2.2.2.2.1 i) j p.1),
      Function.update ω.2.2.2.2.2 i (Function.update (ω.2.2.2.2.2 i) j p.2))
  have hupd_y : ∀ (ω : Ω) (p : Y j × Y₂ j), (upd ω p).2.2.2.2.1 i j = p.1 := fun ω p ↦ by
    simp [upd]
  have hupd_y₂ : ∀ (ω : Ω) (p : Y j × Y₂ j), (upd ω p).2.2.2.2.2 i j = p.2 := fun ω p ↦ by
    simp [upd]
  have hQ_upd : ∀ (ω : Ω) (p : Y j × Y₂ j), Q_ji (upd ω p) = Q_ji ω := fun ω p ↦ by
    refine Prod.ext (funext fun r ↦ ?_) (Prod.ext (funext fun r ↦ ?_)
      (Prod.ext (funext fun r ↦ ?_) (Prod.ext (funext fun r ↦ ?_) rfl)))
    · change (upd ω p).2.2.2.2.1 r.1 j = ω.2.2.2.2.1 r.1 j
      simp [upd, Function.update_of_ne (Fin.ne_of_lt r.2)]
    · funext i'; change (upd ω p).2.2.2.2.1 i' r.1 = ω.2.2.2.2.1 i' r.1
      by_cases hi : i' = i
      · subst hi; simp [upd, Function.update_of_ne (Fin.ne_of_lt r.2)]
      · simp [upd, Function.update_of_ne hi]
    · change (upd ω p).2.2.2.2.2 r.1 j = ω.2.2.2.2.2 r.1 j
      simp [upd, Function.update_of_ne
        ((Nat.lt_of_lt_of_le (Nat.lt_succ_self i.val) r.2).ne' ∘ Fin.val_eq_of_eq)]
    · funext i'; change (upd ω p).2.2.2.2.2 i' r.1 = ω.2.2.2.2.2 i' r.1
      by_cases hi : i' = i
      · subst hi; simp [upd, Function.update_of_ne
          ((Nat.lt_of_lt_of_le (Nat.lt_succ_self j.val) r.2).ne' ∘ Fin.val_eq_of_eq)]
      · simp [upd, Function.update_of_ne hi]
  let P_rest (ω : Ω) : ℝ≥0∞ :=
    (M₀ : ℝ≥0∞)⁻¹ * (M₁ : ℝ≥0∞)⁻¹ * C.enc₁ ω.1 ω.2.1 ω.2.2.1 * C.enc₂ ω.1 ω.2.2.2.1 *
      ((∏ i' ∈ Finset.univ.erase i, ∏ j' : Fin L,
        W j' (ω.2.2.1 i' j', ω.2.2.2.1 i' j') (ω.2.2.2.2.1 i' j', ω.2.2.2.2.2 i' j')) *
      (∏ j' ∈ Finset.univ.erase j,
        W j' (ω.2.2.1 i j', ω.2.2.2.1 i j') (ω.2.2.2.2.1 i j', ω.2.2.2.2.2 i j')))
  have hP_factor : ∀ ω : Ω,
      P_pmf ω = P_rest ω * W j (ω.2.2.1 i j, ω.2.2.2.1 i j)
        (ω.2.2.2.2.1 i j, ω.2.2.2.2.2 i j) := fun ω ↦ by
    dsimp only [P_pmf, P_rest]
    rw [CMACBlockCode.jointPMF_apply]
    simp_rw [parallelCMACDiscreteChannel_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    ring
  have hP_rest_upd : ∀ (ω : Ω) (p : Y j × Y₂ j), P_rest (upd ω p) = P_rest ω := fun ω p ↦ by
    dsimp only [P_rest, upd]
    congr 2
    · refine Finset.prod_congr rfl fun i' hi' ↦ Finset.prod_congr rfl fun j' _ ↦ ?_
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
    · refine Finset.prod_congr rfl fun j' hj' ↦ ?_
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  let Ω₀ := {ω : Ω | ω.2.2.2.2.1 i j = y ∧ ω.2.2.2.2.2 i j = y₂}
  let e_split : Ω₀ × (Y j × Y₂ j) ≃ Ω :=
    { toFun := fun ⟨⟨ω, _⟩, p⟩ ↦ upd ω p
      invFun := fun ω ↦
        (⟨upd ω (y, y₂), ⟨hupd_y ω (y, y₂), hupd_y₂ ω (y, y₂)⟩⟩,
          (ω.2.2.2.2.1 i j, ω.2.2.2.2.2 i j))
      left_inv := fun ⟨⟨ω, hy, hy₂⟩, p⟩ ↦ by
        ext1
        · ext1; dsimp only [upd]
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
          refine Prod.ext (funext fun i' ↦ funext fun j' ↦ ?_)
            (funext fun i' ↦ funext fun j' ↦ ?_)
          · by_cases hi : i' = i
            · subst hi; by_cases hj : j' = j
              · subst hj; simp [hy]
              · simp [hj]
            · simp [Function.update_of_ne hi]
          · by_cases hi : i' = i
            · subst hi; by_cases hj : j' = j
              · subst hj; simp [hy₂]
              · simp [hj]
            · simp [Function.update_of_ne hi]
        · exact Prod.ext (hupd_y ω p) (hupd_y₂ ω p)
      right_inv := fun ω ↦ by
        dsimp only [upd]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
        refine Prod.ext (funext fun i' ↦ funext fun j' ↦ ?_)
          (funext fun i' ↦ funext fun j' ↦ ?_) <;>
          · by_cases hi : i' = i
            · subst hi; simp
            · simp [Function.update_of_ne hi] }
  have heq_cond : ∀ ω : Ω,
      (Q_ji ω = q₀ ∧ ω.2.1 = w₁ ∧ ω.2.2.1 i j = x₁) → ω.2.2.2.1 i j = q₀.2.2.2.2.1 j i := by
    rintro ω ⟨hQ, _, _⟩; exact congrArg (fun q ↦ q.2.2.2.2.1 j i) hQ
  let S₀ : Ω₀ → Prop := fun ⟨ω, _⟩ ↦ Q_ji ω = q₀ ∧ ω.2.1 = w₁ ∧ ω.2.2.1 i j = x₁
  have hLHS : P_pmf.map (fun ω ↦ (Q_ji ω, ω.2.1, ω.2.2.1 i j, ω.2.2.2.2.1 i j, ω.2.2.2.2.2 i j))
      (q₀, w₁, x₁, y, y₂) = (∑ ω₀ : Ω₀, if S₀ ω₀ then P_rest ω₀.1 else 0) *
        W j (x₁, q₀.2.2.2.2.1 j i) (y, y₂) := by
    rw [PMF.map_apply, tsum_fintype, ← e_split.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ (ω₀ : Ω₀) (p : Y j × Y₂ j),
        (if (q₀, w₁, x₁, y, y₂) =
            (Q_ji (e_split (ω₀, p)), (e_split (ω₀, p)).2.1, (e_split (ω₀, p)).2.2.1 i j,
              (e_split (ω₀, p)).2.2.2.2.1 i j, (e_split (ω₀, p)).2.2.2.2.2 i j)
          then P_pmf (e_split (ω₀, p)) else 0) =
          if p = (y, y₂) then
            (if S₀ ω₀ then P_rest ω₀.1 else 0) * W j (x₁, q₀.2.2.2.2.1 j i) (y, y₂)
          else 0 := fun ω₀ p ↦ by
      dsimp only [e_split, Equiv.coe_fn_mk]
      have hQ' := hQ_upd ω₀.1 p
      have hy' := hupd_y ω₀.1 p
      have hy₂' := hupd_y₂ ω₀.1 p
      by_cases hp : p = (y, y₂)
      · subst hp; by_cases hs : S₀ ω₀
        · have hx₂ := heq_cond ω₀.1 hs
          have hw₁' : (upd ω₀.1 (y, y₂)).2.1 = w₁ := hs.2.1
          have hx₁' : (upd ω₀.1 (y, y₂)).2.2.1 i j = x₁ := hs.2.2
          simp only [hs, hy', hy₂', hQ', hw₁', hx₁', hs.1, ↓reduceIte]
          rw [hP_factor, hP_rest_upd, hupd_y, hupd_y₂,
            show (upd ω₀.1 (y, y₂)).2.2.1 i j = x₁ from hs.2.2,
            show (upd ω₀.1 (y, y₂)).2.2.2.1 i j = q₀.2.2.2.2.1 j i from hx₂]
        · simp only [hs, ↓reduceIte, zero_mul, ite_eq_right_iff]; intro heq; exfalso; apply hs
          exact ⟨hQ'.symm.trans (congrArg Prod.fst heq).symm,
            (congrArg (fun t ↦ t.2.1) heq).symm, (congrArg (fun t ↦ t.2.2.1) heq).symm⟩
      · simp only [hp, ↓reduceIte, ite_eq_right_iff]; intro heq; exfalso; apply hp
        exact Prod.ext (hy'.symm.trans (congrArg (fun t ↦ t.2.2.2.1) heq).symm)
          (hy₂'.symm.trans (congrArg (fun t ↦ t.2.2.2.2) heq).symm)
    rw [Finset.sum_congr rfl fun ω₀ _ ↦ Finset.sum_congr rfl fun p _ ↦ by convert hterm ω₀ p]
    simp [Finset.sum_mul]
  have hRHS : P_pmf.map (fun ω ↦ (Q_ji ω, ω.2.1, ω.2.2.1 i j)) (q₀, w₁, x₁) =
      ∑ ω₀ : Ω₀, if S₀ ω₀ then P_rest ω₀.1 else 0 := by
    rw [PMF.map_apply, tsum_fintype, ← e_split.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ (ω₀ : Ω₀) (p : Y j × Y₂ j),
        (if (q₀, w₁, x₁) =
            (Q_ji (e_split (ω₀, p)), (e_split (ω₀, p)).2.1, (e_split (ω₀, p)).2.2.1 i j)
          then P_pmf (e_split (ω₀, p)) else 0) =
          (if S₀ ω₀ then P_rest ω₀.1 else 0) * W j (x₁, q₀.2.2.2.2.1 j i) p := fun ω₀ p ↦ by
      dsimp only [e_split, Equiv.coe_fn_mk]
      have hQ' := hQ_upd ω₀.1 p
      by_cases hs : S₀ ω₀
      · have hx₂ := heq_cond ω₀.1 hs
        have hcond : (q₀, w₁, x₁) = (Q_ji (upd ω₀.1 p), (upd ω₀.1 p).2.1,
            (upd ω₀.1 p).2.2.1 i j) :=
          Prod.ext (hs.1.symm.trans hQ'.symm) (Prod.ext hs.2.1.symm hs.2.2.symm)
        simp only [hcond, hs, ↓reduceIte, hP_factor, hP_rest_upd, hupd_y, hupd_y₂]
        rw [show (upd ω₀.1 p).2.2.1 i j = x₁ from hs.2.2,
          show (upd ω₀.1 p).2.2.2.1 i j = q₀.2.2.2.2.1 j i from hx₂]
      · have hcond : ¬((q₀, w₁, x₁) = (Q_ji (upd ω₀.1 p), (upd ω₀.1 p).2.1,
            (upd ω₀.1 p).2.2.1 i j)) := fun heq ↦ hs
          ⟨hQ'.symm.trans (congrArg Prod.fst heq).symm,
            (congrArg (fun t ↦ t.2.1) heq).symm, (congrArg (fun t ↦ t.2.2) heq).symm⟩
        simp [hcond, hs]
    have hsumW : (∑ p : Y j × Y₂ j, W j (x₁, q₀.2.2.2.2.1 j i) p) = 1 := by
      have h := (W j (x₁, q₀.2.2.2.2.1 j i)).tsum_coe
      rwa [tsum_fintype] at h
    trans (∑ ω₀ : Ω₀, ∑ p : Y j × Y₂ j,
      (if S₀ ω₀ then P_rest ω₀.1 else 0) * W j (x₁, q₀.2.2.2.2.1 j i) p)
    · exact Finset.sum_congr rfl fun ω₀ _ ↦ Finset.sum_congr rfl fun p _ ↦ by convert hterm ω₀ p
    · rw [Finset.sum_congr rfl fun ω₀ _ ↦ (Finset.mul_sum _ _ _).symm]
      simp [hsumW]
  rw [hLHS, hRHS]

private lemma timeShare_subchannelJointPMF_eq
    {L n M₀ M₁ : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type*}
    [∀ j, Finite (X₁ j)] [∀ j, Finite (X₂ j)] [∀ j, Finite (Y j)] [∀ j, Finite (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j)))
    (C : CMACBlockCode (∀ j, X₁ j) (∀ j, X₂ j) (∀ j, Y j) (∀ j, Y₂ j) n M₀ M₁)
    (hn : 0 < n) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (x₁₀ : ∀ j, X₁ j) (j : Fin L) :
    let Ω_code := Fin M₀ × Fin M₁ × (Fin n → ∀ k, X₁ k) × (Fin n → ∀ k, X₂ k) ×
      (Fin n → ∀ k, Y k) × (Fin n → ∀ k, Y₂ k)
    let QType (i : Fin n) := ({r : Fin n // r.val < i.val} → Y j) ×
      (∀ r : {r : Fin L // r.val < j.val}, Fin n → Y r.1) ×
      ({r : Fin n // i.val + 1 ≤ r.val} → Y₂ j) ×
      (∀ r : {r : Fin L // j.val + 1 ≤ r.val}, Fin n → Y₂ r.1) ×
      (∀ j' : Fin L, Fin n → X₂ j') × Fin M₀
    let Q_space := Σ i : Fin n, QType i
    let U_space := Q_space × Fin M₁
    let Q_fun (i : Fin n) (ω : Ω_code) : QType i :=
      converseAuxQ (fun ω : Ω_code ↦ ω.1) (fun j' i' ω ↦ ω.2.2.2.1 i' j')
        (fun j' i' ω ↦ ω.2.2.2.2.1 i' j') (fun j' i' ω ↦ ω.2.2.2.2.2 i' j') j i ω
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let P_ts_pmf : PMF (Fin n × Ω_code) :=
      (PMF.uniformFintype (Fin n)).bind fun i ↦
        (C.jointPMF (parallelCMACDiscreteChannel W) hM₀ hM₁).map (fun ω ↦ (i, ω))
    let Φ (x : Fin n × Ω_code) : Q_space × U_space × X₁ j × X₂ j × Y j × Y₂ j :=
      let q : Q_space := ⟨x.1, Q_fun x.1 x.2⟩
      (q, (q, x.2.2.1), x.2.2.2.1 x.1 j, x.2.2.2.2.1 x.1 j,
        x.2.2.2.2.2.1 x.1 j, x.2.2.2.2.2.2 x.1 j)
    let M : PMF (Q_space × U_space × X₁ j × X₂ j × Y j × Y₂ j) := P_ts_pmf.map Φ
    let pQX₂ : PMF (Q_space × X₂ j) := M.map fun z ↦ (z.1, z.2.2.2.1)
    let pU (q : Q_space) : PMF U_space :=
      if hq : M.map Prod.fst q ≠ 0 then (M.fiberCond Prod.fst q hq).map fun z ↦ z.2.1
      else PMF.pure (q, ⟨0, hM₁⟩)
    let pX₁ (u : U_space) : PMF (X₁ j) :=
      if hu : M.map (fun z ↦ z.2.1) u ≠ 0 then
        (M.fiberCond (fun z ↦ z.2.1) u hu).map fun z ↦ z.2.2.1
      else PMF.pure (x₁₀ j)
    subchannelJointPMF pQX₂ pU pX₁ (W j) = M := by
  classical
  intro Ω_code QType Q_space U_space Q_fun _ P_ts_pmf Φ M pQX₂ pU pX₁
  have _ : ∀ k, Fintype (X₁ k) := fun k ↦ Fintype.ofFinite (X₁ k)
  have _ : ∀ k, Fintype (X₂ k) := fun k ↦ Fintype.ofFinite (X₂ k)
  have _ : ∀ k, Fintype (Y k) := fun k ↦ Fintype.ofFinite (Y k)
  have _ : ∀ k, Fintype (Y₂ k) := fun k ↦ Fintype.ofFinite (Y₂ k)
  let P_code_pmf := C.jointPMF (parallelCMACDiscreteChannel W) hM₀ hM₁
  have hM_sup : ∀ z ∈ M.support, z.2.1.1 = z.1 ∧ z.2.2.2.1 = z.1.2.2.2.2.2.1 j z.1.1 := by
    rintro z hz
    obtain ⟨⟨i', ω'⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact ⟨rfl, rfl⟩
  ext ⟨⟨i, q₀⟩, u, x₁, x₂, y, y₂⟩
  rw [subchannelJointPMF_apply]
  by_cases hx₂ : x₂ = q₀.2.2.2.2.1 j i
  · subst hx₂
    by_cases hu₁ : u.1 = ⟨i, q₀⟩
    · let w₁ : Fin M₁ := u.2
      rw [show u = (⟨i, q₀⟩, w₁) from Prod.ext hu₁ rfl]
      let m₁ := M.map Prod.fst ⟨i, q₀⟩
      let m₂ := M.map (fun z ↦ z.2.1) (⟨i, q₀⟩, w₁)
      let m₃ := M.map (fun z ↦ (z.2.1, z.2.2.1)) ((⟨i, q₀⟩, w₁), x₁)
      have hpQX₂ : pQX₂ (⟨i, q₀⟩, q₀.2.2.2.2.1 j i) = m₁ := by
        dsimp only [pQX₂, m₁]; rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun z ↦ ?_
        by_cases hz : z ∈ M.support
        · have hz_eq := (hM_sup z hz).2
          by_cases hz1 : z.1 = ⟨i, q₀⟩
          · have hz_eq' : z.2.2.2.1 = q₀.2.2.2.2.1 j i :=
              hz_eq.trans (congrArg (fun q : Q_space ↦ q.2.2.2.2.2.1 j q.1) hz1)
            simp [hz1, hz_eq']
          · simp [Ne.symm hz1]
        · rw [(M.apply_eq_zero_iff z).2 hz]; simp
      by_cases hm₁ : m₁ = 0
      · have hM0 : M (⟨i, q₀⟩, (⟨i, q₀⟩, w₁), x₁, q₀.2.2.2.2.1 j i, y, y₂) = 0 :=
          (M.apply_eq_zero_iff _).2 fun hmem ↦ (M.map Prod.fst).apply_eq_zero_iff ⟨i, q₀⟩ |>.1 hm₁
            ((PMF.mem_support_map_iff _ _ _).mpr ⟨_, hmem, rfl⟩)
        rw [hpQX₂, hm₁, zero_mul, zero_mul, zero_mul, hM0]
      · have hpU : pU ⟨i, q₀⟩ (⟨i, q₀⟩, w₁) = m₂ * m₁⁻¹ := by
          dsimp only [pU, m₁, m₂]
          rw [dite_eq_left hm₁, PMF.map_apply]
          have heq : ∀ z, (if (⟨i, q₀⟩, w₁) = z.2.1 then (M.fiberCond Prod.fst ⟨i, q₀⟩ hm₁) z
              else 0) = (if (⟨i, q₀⟩, w₁) = z.2.1 then M z else 0) * m₁⁻¹ := fun z ↦ by
            by_cases hz : z ∈ M.support
            · have hz1 := (hM_sup z hz).1
              by_cases hzu : (⟨i, q₀⟩, w₁) = z.2.1
              · have hzfst : z.1 = ⟨i, q₀⟩ := hz1.symm.trans (congrArg Prod.fst hzu).symm
                simp [hzu, PMF.fiberCond_apply, hzfst, m₁]
              · simp [hzu]
            · simp [PMF.fiberCond_apply, (M.apply_eq_zero_iff z).2 hz]
          refine (tsum_congr fun z ↦ by convert heq z).trans ?_
          rw [ENNReal.tsum_mul_right]; congr 1
          rw [PMF.map_apply]; exact tsum_congr fun z ↦ by convert rfl
        by_cases hm₂ : m₂ = 0
        · have hM0 : M (⟨i, q₀⟩, (⟨i, q₀⟩, w₁), x₁, q₀.2.2.2.2.1 j i, y, y₂) = 0 :=
            (M.apply_eq_zero_iff _).2 fun hmem ↦
              ((M.map (fun z ↦ z.2.1)).apply_eq_zero_iff _).1 hm₂
                ((PMF.mem_support_map_iff _ _ _).mpr ⟨_, hmem, rfl⟩)
          simp [hpQX₂, hpU, hm₂, hM0]
        · have hpX₁ : pX₁ (⟨i, q₀⟩, w₁) x₁ = m₃ * m₂⁻¹ := by
            dsimp only [pX₁, m₂, m₃]
            rw [dite_eq_left hm₂, PMF.map_apply]
            have heq : ∀ z, (if x₁ = z.2.2.1 then
                  (M.fiberCond (fun z ↦ z.2.1) (⟨i, q₀⟩, w₁) hm₂) z else 0) =
                (if ((⟨i, q₀⟩, w₁), x₁) = (z.2.1, z.2.2.1) then M z else 0) * m₂⁻¹ := fun z ↦ by
              by_cases hzx : x₁ = z.2.2.1 <;> by_cases hzu : z.2.1 = (⟨i, q₀⟩, w₁) <;>
                simp [hzx, hzu, PMF.fiberCond_apply, m₂, Ne.symm]
            refine (tsum_congr fun z ↦ by convert heq z).trans ?_
            dsimp only [m₂, m₃]; rw [ENNReal.tsum_mul_right]; congr 1
            rw [PMF.map_apply]; exact tsum_congr fun z ↦ by convert rfl
          have hm₁_top : m₁ ≠ ⊤ := PMF.apply_ne_top _ _
          have hm₂_top : m₂ ≠ ⊤ := PMF.apply_ne_top _ _
          have hcancel : m₁ * (m₂ * m₁⁻¹) * (m₃ * m₂⁻¹) = m₃ := by
            calc m₁ * (m₂ * m₁⁻¹) * (m₃ * m₂⁻¹)
                = (m₁ * m₁⁻¹) * ((m₂ * m₂⁻¹) * m₃) := by ring
              _ = 1 * (1 * m₃) := by
                  rw [ENNReal.mul_inv_cancel hm₁ hm₁_top, ENNReal.mul_inv_cancel hm₂ hm₂_top]
              _ = m₃ := by ring
          rw [hpQX₂, hpU, hpX₁, hcancel]
          have hm₃_eval : m₃ = (n : ℝ≥0∞)⁻¹ *
              (P_code_pmf.map fun ω ↦ (Q_fun i ω, ω.2.1, ω.2.2.1 i j)) (q₀, w₁, x₁) := by
            dsimp only [m₃, M]
            rw [PMF.map_comp]
            refine pmf_ts_eval hn P_code_pmf
              (fun k ω ↦ (((⟨k, Q_fun k ω⟩ : Q_space), ω.2.1), ω.2.2.1 k j))
              (fun ω ↦ (Q_fun i ω, ω.2.1, ω.2.2.1 i j)) i (((⟨i, q₀⟩ : Q_space), w₁), x₁)
              (q₀, w₁, x₁) fun k ω ↦ ?_
            constructor
            · intro heq; obtain rfl : k = i := (congrArg (fun t ↦ t.1.1.1) heq).symm
              exact ⟨rfl,
                Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg (fun t ↦ t.1.1) heq)).2)
                  (Prod.ext (congrArg (fun t ↦ t.1.2) heq)
                    (congrArg (fun t : (Q_space × Fin M₁) × X₁ j ↦ t.2) heq))⟩
            · rintro ⟨hik, heq⟩; subst k; simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨hq, hw, hx⟩; simp [hq, hw, hx]
          have hM_eval : M (⟨i, q₀⟩, (⟨i, q₀⟩, w₁), x₁, q₀.2.2.2.2.1 j i, y, y₂) =
              (n : ℝ≥0∞)⁻¹ * (P_code_pmf.map
                fun ω ↦ (Q_fun i ω, ω.2.1, ω.2.2.1 i j, ω.2.2.2.2.1 i j, ω.2.2.2.2.2 i j))
                (q₀, w₁, x₁, y, y₂) := by
            dsimp only [M]
            rw [show (Φ : Fin n × Ω_code → _) = fun x ↦ Φ (x.1, x.2) from rfl]
            refine pmf_ts_eval hn P_code_pmf (fun k ω ↦ Φ (k, ω))
              (fun ω ↦ (Q_fun i ω, ω.2.1, ω.2.2.1 i j, ω.2.2.2.2.1 i j, ω.2.2.2.2.2 i j)) i
              (⟨i, q₀⟩, (⟨i, q₀⟩, w₁), x₁, q₀.2.2.2.2.1 j i, y, y₂) (q₀, w₁, x₁, y, y₂)
              fun k ω ↦ ?_
            constructor
            · intro heq; obtain rfl : k = i := (congrArg (fun t ↦ t.1.1) heq).symm
              exact ⟨rfl, Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst heq)).2)
                (Prod.ext (congrArg (fun t ↦ t.2.1.2) heq)
                  (Prod.ext (congrArg (fun t ↦ t.2.2.1) heq)
                    (Prod.ext (congrArg (fun t ↦ t.2.2.2.2.1) heq)
                      (congrArg (fun t ↦ t.2.2.2.2.2) heq))))⟩
            · rintro ⟨hik, heq⟩; subst k; simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨hq, hw, hx, hy, hy₂⟩
              dsimp only [Φ]
              refine Prod.ext (by simp [hq]) (Prod.ext (by simp [hq, hw])
                (Prod.ext hx (Prod.ext (congrArg (fun q ↦ q.2.2.2.2.1 j i) hq)
                  (Prod.ext hy hy₂))))
          rw [hm₃_eval, hM_eval, mul_assoc,
            ← code_jointPMF_channel_factor W C hM₀ hM₁ j i q₀ w₁ x₁ y y₂]
    · have hpU0 : pU ⟨i, q₀⟩ u = 0 := by
        dsimp only [pU]; split_ifs with hq
        · rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z ↦ ?_]
          by_cases hz : z ∈ M.support
          · have hz1 := (hM_sup z hz).1
            by_cases hz_fst : z.1 = ⟨i, q₀⟩
            · have hne : u ≠ z.2.1 := fun heq ↦ hu₁ (by rw [heq, hz1, hz_fst])
              simp [hne]
            · simp [PMF.fiberCond_apply, hz_fst]
          · simp [PMF.fiberCond_apply, (M.apply_eq_zero_iff z).2 hz]
        · rw [PMF.pure_apply]; split_ifs with h
          · exact False.elim (hu₁ (congrArg Prod.fst h))
          · rfl
      have hM0 : M (⟨i, q₀⟩, u, x₁, q₀.2.2.2.2.1 j i, y, y₂) = 0 :=
        (M.apply_eq_zero_iff _).2 fun hmem ↦ hu₁ (hM_sup _ hmem).1
      rw [hpU0, mul_zero, zero_mul, zero_mul, hM0]
  · have hpQX0 : pQX₂ (⟨i, q₀⟩, x₂) = 0 := by
      dsimp only [pQX₂]; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z ↦ ?_]
      by_cases hz : z ∈ M.support
      · have hz2 := (hM_sup z hz).2
        by_cases hz_fst : z.1 = ⟨i, q₀⟩
        · have hne : (⟨i, q₀⟩, x₂) ≠ (z.1, z.2.2.2.1) := fun heq ↦ hx₂
            ((congrArg Prod.snd heq).trans
              (hz2.trans (congrArg (fun q : Q_space ↦ q.2.2.2.2.2.1 j q.1) hz_fst)))
          simp [hne]
        · have hne : (⟨i, q₀⟩, x₂) ≠ (z.1, z.2.2.2.1) :=
            fun heq ↦ hz_fst (congrArg Prod.fst heq).symm
          simp [hne]
      · simp [(M.apply_eq_zero_iff z).2 hz]
    have hM0 : M (⟨i, q₀⟩, u, x₁, x₂, y, y₂) = 0 :=
      (M.apply_eq_zero_iff _).2 fun hmem ↦ by
        have h := (hM_sup _ hmem).2
        dsimp only at h
        exact hx₂ h
    rw [hpQX0, zero_mul, zero_mul, zero_mul, hM0]

private lemma condMutualInfoRVReal_eq_zero_of_ae_eq_fst
    {Q X₁ X₂ Y Y₂ Z : Type*} [Fintype Q] [Fintype X₂] [Fintype Z]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSpace Y₂]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : Measure (Q × Q × X₁ × X₂ × Y × Y₂)) [IsProbabilityMeasure P]
    (h_ae : (rvU : Q × Q × X₁ × X₂ × Y × Y₂ → Q) =ᵐ[P] rvQ)
    (rvZ : Q × Q × X₁ × X₂ × Y × Y₂ → Z) (hrvZ : Measurable rvZ) :
    condMutualInfoRVReal rvU rvZ (fun ω ↦ (rvX₂ ω, rvQ ω)) P = 0 := by
  have heq : P.map (fun ω ↦ (rvU ω, (rvX₂ ω, rvQ ω))) =
      P.map (fun ω ↦ ((Prod.snd ∘ fun ω' ↦ (rvX₂ ω', rvQ ω')) ω, (rvX₂ ω, rvQ ω))) :=
    Measure.map_congr (h_ae.mono fun ω hω ↦ by simp [hω])
  have hH0 : condEntropyRVReal rvU (fun ω ↦ (rvX₂ ω, rvQ ω)) P = 0 := by
    rw [condEntropyRVReal_def, heq,
      ← condEntropyRVReal_def (Prod.snd ∘ fun ω ↦ (rvX₂ ω, rvQ ω)) (fun ω ↦ (rvX₂ ω, rvQ ω)) P]
    exact condEntropyRVReal_comp_self (g := Prod.snd) measurable_snd
      (measurable_rvX₂.prodMk measurable_rvQ).aemeasurable
  have hnn1 : 0 ≤ condEntropyRVReal rvU (fun ω ↦ (rvZ ω, rvX₂ ω, rvQ ω)) P :=
    condEntropyRVReal_nonneg _ _ P
  have hnn2 : 0 ≤ condMutualInfoRVReal rvU rvZ (fun ω ↦ (rvX₂ ω, rvQ ω)) P :=
    condMutualInfoRVReal_nonneg measurable_rvU.aemeasurable hrvZ.aemeasurable
      (measurable_rvX₂.prodMk measurable_rvQ).aemeasurable
  rw [condMutualInfoRVReal_eq_cond_sub measurable_rvU.aemeasurable hrvZ.aemeasurable
    (measurable_rvX₂.prodMk measurable_rvQ).aemeasurable] at hnn2 ⊢
  linarith

private lemma subchannelSecrecyRate_pure_left_eq_zero
    {Q X₁ X₂ Y Y₂ : Type*} [Fintype Q] [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pX₁ : Q → PMF X₁) (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelSecrecyRate pQX₂ PMF.pure pX₁ W = 0 := by
  classical
  have h_ae :
      (rvU : Q × Q × X₁ × X₂ × Y × Y₂ → Q) =ᵐ[subchannelJointMeasure pQX₂ PMF.pure pX₁ W]
        rvQ := by
    rw [Filter.EventuallyEq, ae_iff]
    have hm_set : MeasurableSet {z : Q × Q × X₁ × X₂ × Y × Y₂ | rvU z ≠ rvQ z} :=
      (measurable_rvU.prodMk measurable_rvQ) (Set.toFinite {p : Q × Q | p.1 ≠ p.2}).measurableSet
    rw [subchannelJointMeasure_def, PMF.toMeasure_apply _ hm_set]
    refine tsum_eq_zero_iff.mpr fun z ↦ ?_
    by_cases hz : rvU z ≠ rvQ z
    · rw [Set.indicator_of_mem hz, subchannelJointPMF_apply]
      have hp0 : (PMF.pure z.1 : PMF Q) z.2.1 = 0 := by
        rw [PMF.pure_apply, ite_eq_right_iff]
        intro h; exact False.elim (hz h)
      simp [hp0]
    · rw [Set.indicator_of_notMem hz]
  rw [subchannelSecrecyRate_def,
    condMutualInfoRVReal_eq_zero_of_ae_eq_fst _ h_ae rvY measurable_rvY,
    condMutualInfoRVReal_eq_zero_of_ae_eq_fst _ h_ae rvY₂ measurable_rvY₂, sub_self]

private lemma subchannelCommonRate_pure_left_eq
    {Q U X₁ X₂ Y Y₂ : Type*} [MeasurableSpace Q] [MeasurableSpace U] [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁) (W : (X₁ × X₂ → PMF (Y × Y₂))) :
    subchannelCommonRate pQX₂ PMF.pure (fun q ↦ (pU q).bind pX₁) W =
      subchannelCommonRate pQX₂ pU pX₁ W := by
  let Θ : Q × U × X₁ × X₂ × Y × Y₂ → Q × Q × X₁ × X₂ × Y × Y₂ := fun ω ↦ (ω.1, ω.1, ω.2.2)
  have hΘ : Measurable Θ := by fun_prop
  have hpmf : subchannelJointPMF pQX₂ PMF.pure (fun q ↦ (pU q).bind pX₁) W =
      (subchannelJointPMF pQX₂ pU pX₁ W).map Θ := by
    rw [subchannelJointPMF_def, subchannelJointPMF_def, PMF.map_bind]
    congr 1; funext qx₂; rw [PMF.pure_bind, PMF.bind_bind, PMF.map_bind]
    congr 1; funext u; rw [PMF.map_bind]; congr 1; funext x₁; rw [PMF.map_comp]; rfl
  rw [subchannelCommonRate_def, subchannelCommonRate_def, subchannelJointMeasure_def, hpmf,
    ← PMF.toMeasure_map _ _ hΘ, mutualInfoRV_def, mutualInfoRV_def,
    Measure.map_map (by fun_prop) hΘ, subchannelJointMeasure_def]; rfl

private lemma condMutualInfoRVReal_timeShare_helper
    {n M₁ : ℕ} (hn : 0 < n) {Ω Z : Type*} {γ : Fin n → Type*}
    {X₂ : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype X₂] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [∀ i, Fintype (γ i)] [∀ i, MeasurableSpace (γ i)] [∀ i, MeasurableSingletonClass (γ i)]
    (P_code : Measure Ω) [IsProbabilityMeasure P_code]
    (W₁ : Ω → Fin M₁) (Q_fun : ∀ i : Fin n, Ω → γ i)
    (Z_rv : Fin n → Ω → Z) (X₂_rv : Fin n → Ω → X₂) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let P_ts : Measure (Fin n × Ω) := (PMF.uniformFintype (Fin n)).toMeasure.prod P_code
    condMutualInfoRVReal (fun x : Fin n × Ω ↦ ((⟨x.1, Q_fun x.1 x.2⟩ : Σ i : Fin n, γ i), W₁ x.2))
        (fun x ↦ Z_rv x.1 x.2)
        (fun x ↦ (X₂_rv x.1 x.2, (⟨x.1, Q_fun x.1 x.2⟩ : Σ i : Fin n, γ i))) P_ts =
      (∑ i : Fin n, condMutualInfoRVReal (fun ω ↦ (Q_fun i ω, W₁ ω))
        (Z_rv i) (fun ω ↦ (X₂_rv i ω, Q_fun i ω)) P_code) / (n : ℝ) := by
  classical
  intro _ P_ts
  rw [condMutualInfoRVReal_prod_self_left
    (q := fun x : Fin n × Ω ↦ (⟨x.1, Q_fun x.1 x.2⟩ : Σ i : Fin n, γ i))
    (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable,
    condMutualInfoRVReal_def,
    condEntropyRVReal_timeShare hn (fun _ ω ↦ W₁ ω) X₂_rv Q_fun
      (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _)
      (fun _ ↦ measurable_of_finite _),
    condEntropyRVReal_timeShare hn Z_rv X₂_rv Q_fun
      (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _)
      (fun _ ↦ measurable_of_finite _),
    condEntropyRVReal_timeShare hn (fun i ω ↦ (W₁ ω, Z_rv i ω)) X₂_rv Q_fun
      (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _)
      (fun _ ↦ measurable_of_finite _)]
  have h_inner : ∀ i : Fin n,
      condMutualInfoRVReal (fun ω ↦ (Q_fun i ω, W₁ ω)) (Z_rv i)
        (fun ω ↦ (X₂_rv i ω, Q_fun i ω)) P_code =
      condEntropyRVReal W₁ (fun ω ↦ (X₂_rv i ω, Q_fun i ω)) P_code +
        condEntropyRVReal (Z_rv i) (fun ω ↦ (X₂_rv i ω, Q_fun i ω)) P_code -
        condEntropyRVReal (fun ω ↦ (W₁ ω, Z_rv i ω)) (fun ω ↦ (X₂_rv i ω, Q_fun i ω)) P_code :=
    fun i ↦ by
      rw [condMutualInfoRVReal_prod_self_left (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aemeasurable, condMutualInfoRVReal_def]
  simp_rw [h_inner, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_div, add_div]

universe u in
private theorem parallelOperationalSecrecyRegion_subset_closure_parallelSecrecyCapacityRegion
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Finite (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSingletonClass (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    parallelOperationalSecrecyRegion W ⊆ closure (parallelSecrecyCapacityRegion W) := by
  classical
  have _ : ∀ j, Fintype (X₁ j) := fun j ↦ Fintype.ofFinite (X₁ j)
  intro R hR
  rw [mem_parallelOperationalSecrecyRegion_iff, isAchievableCMACRatePair_iff] at hR
  rcases hR with ⟨hR₀, hR₁, hcode⟩
  rw [Metric.mem_closure_iff]
  intro η hη
  let K : ℝ := ∑ j : Fin L, Real.log (Fintype.card (Y j) : ℝ)
  have hK_nn : 0 ≤ K := by
    by_cases hL : L = 0
    · subst hL; simp [K]
    · obtain ⟨_, hN0, hcode0⟩ := hcode (1 / 2) (by norm_num)
      obtain ⟨M₀, M₁, hM₀, hM₁, C, _, _, _, _⟩ := hcode0 _ le_rfl
      obtain ⟨z₀, _⟩ := (C.jointPMF (parallelCMACDiscreteChannel W) hM₀ hM₁).support_nonempty
      exact Finset.sum_nonneg fun j _ ↦ Real.log_nonneg (by
        have _ : Nonempty (Y j) := ⟨z₀.2.2.2.2.1 ⟨0, hN0⟩ j⟩
        exact_mod_cast (Fintype.card_pos (α := Y j)))
  let ε : ℝ := min (1 / 2) (η / (16 * (K + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_bound : ε ≤ η / (16 * (K + 1)) := min_le_right _ _
  obtain ⟨N, hN, hcode_n⟩ := hcode ε hε_pos
  let n : ℕ := max N (Nat.ceil (16 / η) + 1)
  have hn_pos_nat : 0 < n := lt_of_lt_of_le hN (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  obtain ⟨M₀, M₁, hM₀, hM₁, C, hr₀, hr₁, herr, hsec⟩ := hcode_n n (le_max_left _ _)
  let W_par := parallelCMACDiscreteChannel W
  let Ω_code := Fin M₀ × Fin M₁ × (Fin n → ∀ j, X₁ j) × (Fin n → ∀ j, X₂ j) ×
    (Fin n → ∀ j, Y j) × (Fin n → ∀ j, Y₂ j)
  let P_code : Measure Ω_code := C.jointMeasure W_par hM₀ hM₁
  let P_code_pmf : PMF Ω_code := C.jointPMF W_par hM₀ hM₁
  let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos_nat
  obtain ⟨z₀, _⟩ := P_code_pmf.support_nonempty
  have hW₀_ent : shannonEntropyRVReal (fun ω : Ω_code ↦ ω.1) P_code = Real.log (M₀ : ℝ) := by
    rw [shannonEntropyRVReal_def]
    have hmap : P_code.map (fun ω : Ω_code ↦ ω.1) = (PMF.uniformFintype (Fin M₀)).toMeasure := by
      dsimp only [P_code]
      rw [CMACBlockCode.jointMeasure_def, PMF.toMeasure_map _ _ Measurable.of_discrete,
        cmacJointPMF_map_w₀]
    rw [hmap, shannonEntropyReal_uniformFintype, Fintype.card_fin]
  have hW₁_ent : shannonEntropyRVReal (fun ω : Ω_code ↦ ω.2.1) P_code = Real.log (M₁ : ℝ) := by
    rw [shannonEntropyRVReal_def]
    have hmap : P_code.map (fun ω : Ω_code ↦ ω.2.1) = (PMF.uniformFintype (Fin M₁)).toMeasure := by
      dsimp only [P_code]
      rw [CMACBlockCode.jointMeasure_def, PMF.toMeasure_map _ _ Measurable.of_discrete,
        cmacJointPMF_map_w₁]
    rw [hmap, shannonEntropyReal_uniformFintype, Fintype.card_fin]
  let δ : ℝ := 2 * ε * K + 2 / (n : ℝ)
  have hδ_bound : 2 * ε + δ ≤ η / 2 := by
    have h1 : 2 * ε ≤ η / 8 := by
      have hK1 : (1 : ℝ) ≤ K + 1 := by linarith
      have : ε * 16 ≤ ε * (16 * (K + 1)) := by nlinarith
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (K + 1))).mp hε_bound]
    have h2 : 2 * ε * K ≤ η / 8 := by
      have h3 : 2 * K ≤ 2 * (K + 1) := by linarith
      calc 2 * ε * K = ε * (2 * K) := by ring
        _ ≤ (η / (16 * (K + 1))) * (2 * (K + 1)) :=
            mul_le_mul hε_bound h3 (by positivity) (div_nonneg hη.le (by positivity))
        _ = η / 8 := by field_simp; ring
    have h3 : 2 / (n : ℝ) ≤ η / 8 := by
      have hceil : 16 / η ≤ (n : ℝ) := (Nat.le_ceil (16 / η)).trans
        (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right N _))
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 8)]
      nlinarith [(div_le_iff₀ hη).mp hceil]
    linarith
  have hFano_code : condEntropyRVReal (fun ω : Ω_code ↦ (ω.1, ω.2.1))
      (fun ω : Ω_code ↦ ω.2.2.2.2.1) P_code ≤ (n : ℝ) * δ :=
    cmac_fano_condEntropy_le W C hn_pos_nat hM₀ hM₁ hε_pos.le hε_half herr
  let X₂_rv (j : Fin L) (i : Fin n) (ω : Ω_code) : X₂ j := ω.2.2.2.1 i j
  let Y_rv (j : Fin L) (i : Fin n) (ω : Ω_code) : Y j := ω.2.2.2.2.1 i j
  let Y₂_rv (j : Fin L) (i : Fin n) (ω : Ω_code) : Y₂ j := ω.2.2.2.2.2 i j
  let eY_flip : (∀ j : Fin L, Fin n → Y j) ≃ᵐ (Fin n → ∀ j : Fin L, Y j) :=
    ⟨Equiv.piComm _, Measurable.of_discrete, Measurable.of_discrete⟩
  have hFano : condEntropyRVReal (fun ω : Ω_code ↦ (ω.1, ω.2.1))
      (fun ω j i ↦ Y_rv j i ω) P_code ≤ (n : ℝ) * δ := by
    have heq := condEntropyRVReal_comp_equiv_right eY_flip
      (U := fun ω : Ω_code ↦ (ω.1, ω.2.1)) (V := fun ω j i ↦ Y_rv j i ω) (P := P_code)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    rwa [← heq]
  have hsec_rw : secrecyLeakageRate n (fun ω : Ω_code ↦ ω.1) (fun ω : Ω_code ↦ ω.2.1)
      (fun ω : Ω_code ↦ ω.2.2.2.1) (fun ω : Ω_code ↦ ω.2.2.2.2.2) P_code ≤ ε := by
    rw [CMACBlockCode.secrecyLeakageRate_def] at hsec
    rwa [secrecyLeakageRate_def]
  have hSec_code : shannonEntropyRVReal (fun ω : Ω_code ↦ ω.2.1) P_code ≤
      condEntropyRVReal (fun ω : Ω_code ↦ ω.2.1)
        (fun ω ↦ (ω.2.2.2.2.2, ω.2.2.2.1, ω.1)) P_code + (n : ℝ) * ε :=
    shannonEntropyRVReal_le_of_secrecyLeakageRate_le hn_pos_nat
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable hsec_rw
  let eSec : ((∀ j : Fin L, Fin n → Y₂ j) × (∀ j : Fin L, Fin n → X₂ j) × Fin M₀) ≃ᵐ
      ((Fin n → ∀ j : Fin L, Y₂ j) × (Fin n → ∀ j : Fin L, X₂ j) × Fin M₀) :=
    ⟨(Equiv.piComm _).prodCongr ((Equiv.piComm _).prodCongr (Equiv.refl _)),
      Measurable.of_discrete, Measurable.of_discrete⟩
  have hSec : shannonEntropyRVReal (fun ω : Ω_code ↦ ω.2.1) P_code ≤
      condEntropyRVReal (fun ω : Ω_code ↦ ω.2.1)
        (fun ω ↦ ((fun j i ↦ Y₂_rv j i ω), (fun j i ↦ X₂_rv j i ω), ω.1)) P_code +
        (n : ℝ) * ε := by
    have heq := condEntropyRVReal_comp_equiv_right eSec
      (U := fun ω : Ω_code ↦ ω.2.1)
      (V := fun ω ↦ ((fun j i ↦ Y₂_rv j i ω), (fun j i ↦ X₂_rv j i ω), ω.1)) (P := P_code)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    rwa [← heq]
  have hR₀_code : (n : ℝ) * (R.1 - ε) ≤ shannonEntropyRVReal (fun ω : Ω_code ↦ ω.1) P_code := by
    rw [hW₀_ent, ← le_div_iff₀' hn_pos]; exact hr₀
  have hR₁_code : (n : ℝ) * (R.2 - ε) ≤ shannonEntropyRVReal (fun ω : Ω_code ↦ ω.2.1) P_code := by
    rw [hW₁_ent, ← le_div_iff₀' hn_pos]; exact hr₁
  have hts := converse_time_sharing_bound hn_pos_nat
    (P := P_code) (W₀ := fun ω : Ω_code ↦ ω.1) (W₁ := fun ω : Ω_code ↦ ω.2.1)
    (X₂_rv := X₂_rv) (Y_rv := Y_rv) (Y₂_rv := Y₂_rv)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    hR₀_code hR₁_code hFano hSec
  let QType (j : Fin L) (i : Fin n) : Type u :=
    (∀ r : {r : Fin n // r.val < i.val}, Y j) ×
      (∀ r : {r : Fin L // r.val < j.val}, Fin n → Y r.1) ×
      (∀ r : {r : Fin n // i.val + 1 ≤ r.val}, Y₂ j) ×
      (∀ r : {r : Fin L // j.val + 1 ≤ r.val}, Fin n → Y₂ r.1) ×
      (∀ j' : Fin L, Fin n → X₂ j') × Fin M₀
  let Q_space (j : Fin L) : Type u := Σ i : Fin n, QType j i
  let U_space (j : Fin L) : Type u := Q_space j × Fin M₁
  let Q_fun (j : Fin L) (i : Fin n) (ω : Ω_code) : QType j i :=
    converseAuxQ (fun ω : Ω_code ↦ ω.1) X₂_rv Y_rv Y₂_rv j i ω
  let P_ts_pmf : PMF (Fin n × Ω_code) :=
    (PMF.uniformFintype (Fin n)).bind fun i ↦ P_code_pmf.map (fun ω ↦ (i, ω))
  let P_ts : Measure (Fin n × Ω_code) := (PMF.uniformFintype (Fin n)).toMeasure.prod P_code
  have hP_ts_eq : P_ts_pmf.toMeasure = P_ts := by
    refine Measure.ext_of_singleton fun ⟨i, ω⟩ ↦ ?_
    dsimp only [P_ts, P_code]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← Set.singleton_prod_singleton,
      Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      CMACBlockCode.jointMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    dsimp only [P_ts_pmf, P_code_pmf]
    rw [PMF.bind_apply, tsum_eq_single i]
    · congr 1; rw [PMF.map_apply, tsum_eq_single ω]
      · simp only [↓reduceIte]
      · intro ω' hω'; simp [hω'.symm]
    · intro i' hi'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun ω' ↦ by simp [hi'.symm], mul_zero]
  let Φ_j (j : Fin L) (x : Fin n × Ω_code) :
      Q_space j × U_space j × X₁ j × X₂ j × Y j × Y₂ j :=
    let q : Q_space j := ⟨x.1, Q_fun j x.1 x.2⟩
    (q, (q, x.2.2.1), x.2.2.2.1 x.1 j, x.2.2.2.2.1 x.1 j,
      x.2.2.2.2.2.1 x.1 j, x.2.2.2.2.2.2 x.1 j)
  let M_j (j : Fin L) : PMF (Q_space j × U_space j × X₁ j × X₂ j × Y j × Y₂ j) :=
    P_ts_pmf.map (Φ_j j)
  let pQX₂ (j : Fin L) : PMF (Q_space j × X₂ j) := (M_j j).map fun z ↦ (z.1, z.2.2.2.1)
  let pU (j : Fin L) (q : Q_space j) : PMF (U_space j) :=
    if hq : (M_j j).map Prod.fst q ≠ 0 then
      ((M_j j).fiberCond Prod.fst q hq).map fun z ↦ z.2.1
    else PMF.pure (q, ⟨0, hM₁⟩)
  let pX₁ (j : Fin L) (u : U_space j) : PMF (X₁ j) :=
    if hu : (M_j j).map (fun z ↦ z.2.1) u ≠ 0 then
      ((M_j j).fiberCond (fun z ↦ z.2.1) u hu).map fun z ↦ z.2.2.1
    else PMF.pure (z₀.2.2.1 ⟨0, hn_pos_nat⟩ j)
  have hMeas_j : ∀ j : Fin L,
      subchannelJointMeasure (pQX₂ j) (pU j) (pX₁ j) (W j) = P_ts.map (Φ_j j) := fun j ↦ by
    have hM_j_eq := timeShare_subchannelJointPMF_eq W C hn_pos_nat hM₀ hM₁
      (z₀.2.2.1 ⟨0, hn_pos_nat⟩) j
    rw [subchannelJointMeasure_def, hM_j_eq, ← hP_ts_eq]
    exact (PMF.toMeasure_map (Φ_j j) P_ts_pmf Measurable.of_discrete).symm
  have hSec_sum :
      (∑ j : Fin L, subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j)) =
        ∑ j : Fin L, (∑ i : Fin n,
          (condMutualInfoRVReal (fun ω ↦ (Q_fun j i ω, ω.2.1)) (Y_rv j i)
            (fun ω ↦ (X₂_rv j i ω, Q_fun j i ω)) P_code -
          condMutualInfoRVReal (fun ω ↦ (Q_fun j i ω, ω.2.1)) (Y₂_rv j i)
            (fun ω ↦ (X₂_rv j i ω, Q_fun j i ω)) P_code)) / (n : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [subchannelSecrecyRate_def, hMeas_j j]
    have hm : Measurable (Φ_j j) := Measurable.of_discrete
    have hY_ts : condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) (P_ts.map (Φ_j j)) =
        (∑ i : Fin n, condMutualInfoRVReal (fun ω ↦ (Q_fun j i ω, ω.2.1))
          (Y_rv j i) (fun ω ↦ (X₂_rv j i ω, Q_fun j i ω)) P_code) / (n : ℝ) := by
      have hpull : condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) (P_ts.map (Φ_j j)) =
          condMutualInfoRVReal
            (fun x : Fin n × Ω_code ↦ ((⟨x.1, Q_fun j x.1 x.2⟩ : Q_space j), x.2.2.1))
            (fun x ↦ Y_rv j x.1 x.2)
            (fun x ↦ (X₂_rv j x.1 x.2, (⟨x.1, Q_fun j x.1 x.2⟩ : Q_space j))) P_ts := by
        simp only [condMutualInfoRVReal_def, condEntropyRVReal_def]
        rw [Measure.map_map (measurable_rvU.prodMk (measurable_rvX₂.prodMk measurable_rvQ)) hm,
          Measure.map_map (measurable_rvY.prodMk (measurable_rvX₂.prodMk measurable_rvQ)) hm,
          Measure.map_map ((measurable_rvU.prodMk measurable_rvY).prodMk
            (measurable_rvX₂.prodMk measurable_rvQ)) hm]
        rfl
      rw [hpull]
      exact condMutualInfoRVReal_timeShare_helper hn_pos_nat P_code (fun ω ↦ ω.2.1) (Q_fun j)
        (Y_rv j) (X₂_rv j)
    have hY₂_ts : condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) (P_ts.map (Φ_j j)) =
        (∑ i : Fin n, condMutualInfoRVReal (fun ω ↦ (Q_fun j i ω, ω.2.1))
          (Y₂_rv j i) (fun ω ↦ (X₂_rv j i ω, Q_fun j i ω)) P_code) / (n : ℝ) := by
      have hpull : condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) (P_ts.map (Φ_j j)) =
          condMutualInfoRVReal
            (fun x : Fin n × Ω_code ↦ ((⟨x.1, Q_fun j x.1 x.2⟩ : Q_space j), x.2.2.1))
            (fun x ↦ Y₂_rv j x.1 x.2)
            (fun x ↦ (X₂_rv j x.1 x.2, (⟨x.1, Q_fun j x.1 x.2⟩ : Q_space j))) P_ts := by
        simp only [condMutualInfoRVReal_def, condEntropyRVReal_def]
        rw [Measure.map_map (measurable_rvU.prodMk (measurable_rvX₂.prodMk measurable_rvQ)) hm,
          Measure.map_map (measurable_rvY₂.prodMk (measurable_rvX₂.prodMk measurable_rvQ)) hm,
          Measure.map_map ((measurable_rvU.prodMk measurable_rvY₂).prodMk
            (measurable_rvX₂.prodMk measurable_rvQ)) hm]
        rfl
      rw [hpull]
      exact condMutualInfoRVReal_timeShare_helper hn_pos_nat P_code (fun ω ↦ ω.2.1) (Q_fun j)
        (Y₂_rv j) (X₂_rv j)
    rw [hY_ts, hY₂_ts, ← sub_div, ← Finset.sum_sub_distrib]
  have hCom_le :
      (∑ j : Fin L, (∑ i : Fin n,
        (mutualInfoRV (fun ω ↦ (Q_fun j i ω, X₂_rv j i ω)) (Y_rv j i) P_code).toReal) /
          (n : ℝ)) ≤
      ∑ j : Fin L, subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [subchannelCommonRate_def, hMeas_j j]
    have hm : Measurable (Φ_j j) := Measurable.of_discrete
    have hpull : (mutualInfoRV (fun ω ↦ (rvQ ω, rvX₂ ω)) rvY (P_ts.map (Φ_j j))).toReal =
        (mutualInfoRV
          (fun x : Fin n × Ω_code ↦ ((⟨x.1, Q_fun j x.1 x.2⟩ : Q_space j), X₂_rv j x.1 x.2))
          (fun x ↦ Y_rv j x.1 x.2) P_ts).toReal := by
      rw [mutualInfoRV_def, mutualInfoRV_def,
        Measure.map_map ((measurable_rvQ.prodMk measurable_rvX₂).prodMk measurable_rvY) hm]; rfl
    rw [hpull,
      mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable]
    have hH_T : condEntropyRVReal (fun x : Fin n × Ω_code ↦ Y_rv j x.1 x.2)
          (fun x : Fin n × Ω_code ↦ x.1) P_ts ≤
        shannonEntropyRVReal (fun x : Fin n × Ω_code ↦ Y_rv j x.1 x.2) P_ts :=
      condEntropyRVReal_le_shannonEntropyRVReal Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable
    let eT : Unit × (Σ _ : Fin n, Unit) ≃ᵐ Fin n :=
      ⟨{ toFun := fun z ↦ z.2.1, invFun := fun i ↦ ((), ⟨i, ()⟩),
         left_inv := fun ⟨(), ⟨_, ()⟩⟩ ↦ rfl, right_inv := fun _ ↦ rfl },
        measurable_of_finite _, Measurable.of_discrete⟩
    have hH_T_eq : condEntropyRVReal (fun x : Fin n × Ω_code ↦ Y_rv j x.1 x.2)
          (fun x : Fin n × Ω_code ↦ x.1) P_ts =
        (∑ i : Fin n, shannonEntropyRVReal (Y_rv j i) P_code) / (n : ℝ) := by
      have heq1 := condEntropyRVReal_comp_equiv_right eT
        (U := fun x : Fin n × Ω_code ↦ Y_rv j x.1 x.2)
        (V := fun x : Fin n × Ω_code ↦ ((), (⟨x.1, ()⟩ : Σ _ : Fin n, Unit))) (P := P_ts)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      change condEntropyRVReal (fun x : Fin n × Ω_code ↦ Y_rv j x.1 x.2)
        (eT ∘ fun x : Fin n × Ω_code ↦ ((), (⟨x.1, ()⟩ : Σ _ : Fin n, Unit))) P_ts = _
      rw [heq1, condEntropyRVReal_timeShare hn_pos_nat (Y_rv j) (fun _ _ ↦ ()) (fun _ _ ↦ ())
        (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Measurable.of_discrete)
        (fun _ ↦ Measurable.of_discrete)]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact condEntropyRVReal_const_right ((), ()) Measurable.of_discrete.aemeasurable
    have hH_cond_eq : condEntropyRVReal (fun x : Fin n × Ω_code ↦ Y_rv j x.1 x.2)
          (fun x : Fin n × Ω_code ↦ ((⟨x.1, Q_fun j x.1 x.2⟩ : Q_space j), X₂_rv j x.1 x.2))
          P_ts =
        (∑ i : Fin n, condEntropyRVReal (Y_rv j i)
          (fun ω ↦ (Q_fun j i ω, X₂_rv j i ω)) P_code) / (n : ℝ) := by
      let eProd : X₂ j × Q_space j ≃ᵐ Q_space j × X₂ j :=
        ⟨Equiv.prodComm _ _, measurable_swap, measurable_swap⟩
      have heq1 := condEntropyRVReal_comp_equiv_right eProd
        (U := fun x : Fin n × Ω_code ↦ Y_rv j x.1 x.2)
        (V := fun x : Fin n × Ω_code ↦ (X₂_rv j x.1 x.2, (⟨x.1, Q_fun j x.1 x.2⟩ : Q_space j)))
        (P := P_ts) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      change condEntropyRVReal (fun x : Fin n × Ω_code ↦ Y_rv j x.1 x.2)
        (eProd ∘ fun x : Fin n × Ω_code ↦
          (X₂_rv j x.1 x.2, (⟨x.1, Q_fun j x.1 x.2⟩ : Q_space j))) P_ts = _
      rw [heq1, condEntropyRVReal_timeShare hn_pos_nat (Y_rv j) (X₂_rv j) (Q_fun j)
        (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Measurable.of_discrete)
        (fun _ ↦ Measurable.of_discrete)]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (condEntropyRVReal_comp_equiv_right
        (⟨Equiv.prodComm _ _, measurable_swap, measurable_swap⟩ :
          X₂ j × QType j i ≃ᵐ QType j i × X₂ j)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).symm
    have hmi_i : ∀ i : Fin n,
        (mutualInfoRV (fun ω ↦ (Q_fun j i ω, X₂_rv j i ω)) (Y_rv j i) P_code).toReal =
        shannonEntropyRVReal (Y_rv j i) P_code -
          condEntropyRVReal (Y_rv j i) (fun ω ↦ (Q_fun j i ω, X₂_rv j i ω)) P_code := fun i ↦ by
      rw [mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
        toReal_mutualInfoRV_eq_sub_condEntropyRVReal Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable]
    simp_rw [hmi_i, Finset.sum_sub_distrib, sub_div]; linarith
  let r₀ : ℝ := max 0 (R.1 - (ε + δ))
  let r₁ : ℝ := max 0 (R.2 - (2 * ε + δ))
  have hr₀_nn : 0 ≤ r₀ := le_max_left _ _
  have hr₁_nn : 0 ≤ r₁ := le_max_left _ _
  have hdist : dist (r₀, r₁) R < η := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
    have h0a : R.1 - r₀ ≤ ε + δ := by have := le_max_right (0 : ℝ) (R.1 - (ε + δ)); linarith
    have h0b : r₀ ≤ R.1 := max_le hR₀ (by linarith [hε_pos.le, hδ_nn])
    have h1a : R.2 - r₁ ≤ 2 * ε + δ := by have := le_max_right (0 : ℝ) (R.2 - (2 * ε + δ)); linarith
    have h1b : r₁ ≤ R.2 := max_le hR₁ (by linarith [hε_pos.le, hδ_nn])
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h0b),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1b)]
    exact ⟨by linarith, by linarith⟩
  have hr₀_le : r₀ ≤ ∑ j : Fin L, subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j) := by
    apply max_le
    · refine Finset.sum_nonneg fun j _ ↦ ?_
      rw [subchannelCommonRate_def]; exact ENNReal.toReal_nonneg
    · linarith [hts.2]
  have hr₁_le :
      R.2 - (2 * ε + δ) ≤ ∑ j : Fin L, subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j) := by
    linarith [hts.1, hSec_sum]
  refine ⟨(r₀, r₁), ?_, (dist_comm _ _).trans_lt hdist⟩
  by_cases hsum_nn : 0 ≤ ∑ j : Fin L, subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j)
  · exact ⟨hr₀_nn, hr₁_nn, Q_space, U_space, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      pQX₂, pU, pX₁, max_le hsum_nn hr₁_le, hr₀_le⟩
  · have hr₁_eq : r₁ = 0 := max_eq_left (by linarith)
    refine ⟨hr₀_nn, hr₁_nn, Q_space, Q_space, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      pQX₂, fun _ ↦ PMF.pure, fun j q ↦ (pU j q).bind (pX₁ j), ?_, ?_⟩
    · rw [hr₁_eq]
      simp_rw [subchannelSecrecyRate_pure_left_eq_zero, Finset.sum_const_zero, le_rfl]
    · simp_rw [subchannelCommonRate_pure_left_eq]
      exact hr₀_le

end OperationalConverse

/-! ### Main Theorems 1 & 2 (Operational Capacity Characterizations) and Witness -/

section MainTheorems

universe u in
/-- **Appendix A Operational Converse** (standard Lean axioms only):
every operationally achievable rate pair `R ∈ parallelOperationalSecrecyRegion W` belongs to the
single-letter parallel secrecy capacity region `parallelSecrecyCapacityRegion W`. -/
theorem parallelOperationalSecrecyRegion_subset_parallelSecrecyCapacityRegion
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Finite (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSingletonClass (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    parallelOperationalSecrecyRegion W ⊆ parallelSecrecyCapacityRegion W := by
  have hsub := parallelOperationalSecrecyRegion_subset_closure_parallelSecrecyCapacityRegion W
  rwa [(isClosed_parallelSecrecyCapacityRegion W).closure_eq] at hsub

universe u in
/-- **Theorem 1** (Section II.B & Appendix A, standard Lean axioms only): the operational secrecy
capacity region of the $L$-subchannel discrete memoryless parallel CMAC-CM `W` equals the
single-letter region `parallelSecrecyCapacityRegion W`. -/
theorem parallelOperationalSecrecyRegion_eq_parallelSecrecyCapacityRegion
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Finite (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSingletonClass (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    parallelOperationalSecrecyRegion W = parallelSecrecyCapacityRegion W :=
  Set.Subset.antisymm
    (parallelOperationalSecrecyRegion_subset_parallelSecrecyCapacityRegion W)
    (parallelSecrecyCapacityRegion_subset_operational W)

universe u in
/-- **Theorem 2 Operational Converse** (Section II.C & Appendix B, standard Lean axioms only):
under conditional degradedness (`IsCondDegradedUser2` on `A` and `IsCondDegradedDest` on `Aᶜ`),
every operationally achievable rate pair belongs to `degradedSecrecyCapacityRegion A W`. -/
theorem parallelOperationalSecrecyRegion_subset_degradedSecrecyCapacityRegion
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
    parallelOperationalSecrecyRegion W ⊆ degradedSecrecyCapacityRegion A W :=
  (parallelOperationalSecrecyRegion_subset_parallelSecrecyCapacityRegion W).trans
    (parallelSecrecyCapacityRegion_subset_degraded A W hA hAc)

universe u in
/-- **Theorem 2** (Section II.C & Appendix B, standard Lean axioms only): for the parallel CMAC-CM
with conditionally degraded subchannels (`j ∈ A` satisfying `IsCondDegradedUser2` and `j ∈ Aᶜ`
satisfying `IsCondDegradedDest`), the operational secrecy capacity region equals the degraded
single-letter region `degradedSecrecyCapacityRegion A W`. -/
theorem parallelOperationalSecrecyRegion_eq_degradedSecrecyCapacityRegion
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
    parallelOperationalSecrecyRegion W = degradedSecrecyCapacityRegion A W := by
  rw [parallelOperationalSecrecyRegion_eq_parallelSecrecyCapacityRegion W,
    degradedSecrecyCapacityRegion_eq_parallelSecrecyCapacityRegion A W hA hAc]

private lemma pmf_uniformFintype_prod_toMeasure {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] :
    (PMF.uniformFintype (α × β)).toMeasure =
      (PMF.uniformFintype α).toMeasure.prod (PMF.uniformFintype β).toMeasure := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

private lemma pmf_pi_pure {ι : Type*} [Fintype ι] {α : ι → Type*} (f : ∀ i, α i) :
    PMF.pi (fun i ↦ PMF.pure (f i)) = PMF.pure f := by
  classical
  ext g; rw [PMF.pi_apply, PMF.pure_apply]
  by_cases h : g = f
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i, g i ≠ f i := by by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [PMF.pure_apply, hi₀])

/-- Unconditional operational non-vacuity witness (standard Lean axioms only): the strictly
positive rate pair `(log 2, log 2)` belongs to `parallelOperationalSecrecyRegion` for
`witnessDegradedParallelCMAC`. -/
theorem log_two_pair_mem_parallelOperational_witness :
    (Real.log 2, Real.log 2) ∈ parallelOperationalSecrecyRegion witnessDegradedParallelCMAC := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [mem_parallelOperationalSecrecyRegion_iff, isAchievableCMACRatePair_iff]
  refine ⟨hlog2_nn, hlog2_nn, fun ε hε ↦ ⟨1, Nat.one_pos, fun n hn ↦ ?_⟩⟩
  have hMpos : 0 < 2 ^ n := pow_pos (by norm_num) n
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := Fintype.equivOfCardEq (by simp)
  let C : CMACBlockCode (∀ _ : Fin 2, Bool) (∀ _ : Fin 2, Bool)
      (∀ _ : Fin 2, Bool) (∀ _ : Fin 2, Bool) n (2 ^ n) (2 ^ n) :=
    { enc₁ := fun w₀ w₁ ↦ PMF.pure fun i j ↦ if j = 0 then e w₁ i else e w₀ i
      enc₂ := fun _ ↦ PMF.pure fun _ _ ↦ false
      dec := fun y ↦ (e.symm (fun i ↦ y i 1), e.symm (fun i ↦ y i 0)) }
  have hrate : Real.log ((2 ^ n : ℕ) : ℝ) / (n : ℝ) = Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  let W_par := parallelCMACDiscreteChannel witnessDegradedParallelCMAC
  let g : Fin (2 ^ n) × Fin (2 ^ n) →
      Fin (2 ^ n) × Fin (2 ^ n) × (Fin n → ∀ _ : Fin 2, Bool) × (Fin n → ∀ _ : Fin 2, Bool) ×
        (Fin n → ∀ _ : Fin 2, Bool) × (Fin n → ∀ _ : Fin 2, Bool) :=
    fun p ↦ (p.1, p.2,
      (fun i j ↦ if j = 0 then e p.2 i else e p.1 i),
      (fun _ _ ↦ false),
      (fun i j ↦ if j = 0 then e p.2 i else e p.1 i),
      (fun i j ↦ if j = 0 then false else e p.1 i))
  let _ : Nonempty (Fin (2 ^ n)) := Fin.pos_iff_nonempty.mp hMpos
  have hW_pure : ∀ (x₁ : ∀ _ : Fin 2, Bool) (x₂ : ∀ _ : Fin 2, Bool),
      W_par (x₁, x₂) = PMF.pure (x₁, fun j ↦ if j = 0 then false else x₁ j) := fun x₁ x₂ ↦ by
    ext ⟨y, y₂⟩
    dsimp only [W_par]
    rw [parallelCMACDiscreteChannel_apply, Fin.prod_univ_two, PMF.pure_apply]
    rw [show witnessDegradedParallelCMAC 0 (x₁ 0, x₂ 0) = PMF.pure (x₁ 0, false) from rfl,
      show witnessDegradedParallelCMAC 1 (x₁ 1, x₂ 1) = PMF.pure (x₁ 1, x₁ 1) from rfl,
      PMF.pure_apply, PMF.pure_apply]
    by_cases h0 : y 0 = x₁ 0 <;> by_cases h1 : y 1 = x₁ 1 <;>
      by_cases h20 : y₂ 0 = false <;> by_cases h21 : y₂ 1 = x₁ 1
    · have hy : y = x₁ := funext fun j ↦ by fin_cases j <;> assumption
      have hy₂ : y₂ = fun j ↦ if j = 0 then false else x₁ j :=
        funext fun j ↦ by fin_cases j <;> assumption
      simp [hy, hy₂]
    all_goals
      by_cases heq : (y, y₂) = (x₁, fun j ↦ if j = 0 then false else x₁ j)
      · exfalso
        have := congrFun (congrArg Prod.fst heq) 0
        have := congrFun (congrArg Prod.fst heq) 1
        have := congrFun (congrArg Prod.snd heq) 0
        have := congrFun (congrArg Prod.snd heq) 1
        simp_all
      · simp_all
  have hP : C.jointMeasure W_par hMpos hMpos =
      (PMF.uniformFintype (Fin (2 ^ n) × Fin (2 ^ n))).toMeasure.map g := by
    have hpmf : C.jointPMF W_par hMpos hMpos =
        (PMF.uniformFintype (Fin (2 ^ n) × Fin (2 ^ n))).map g := by
      rw [CMACBlockCode.jointPMF_def, ← pmf_uniformFintype_prod_bind]
      simp only [C, hW_pure, pmf_pi_pure, PMF.pure_bind, PMF.pure_map,
        PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1; funext w₀; congr 1; funext w₁
      dsimp only [g, Function.comp_def]; congr 1
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (funext fun i ↦ funext fun j ↦ by by_cases hj : j = 0 <;> simp [hj])))))
    rw [CMACBlockCode.jointMeasure_def, hpmf, ← PMF.toMeasure_map g _ (measurable_of_countable g)]
  refine ⟨2 ^ n, 2 ^ n, hMpos, hMpos, C, by linarith, by linarith, ?_, ?_⟩
  · rw [CMACBlockCode.avgBlockError_def, hP, Measure.real,
      Measure.map_apply (measurable_of_countable g) MeasurableSet.of_discrete]
    have hpre : g ⁻¹' {ω | C.dec ω.2.2.2.2.1 ≠ (ω.1, ω.2.1)} = ∅ := by
      ext ⟨w₀, w₁⟩
      simp [g, C]
    rw [hpre, measure_empty, ENNReal.toReal_zero]; exact hε.le
  · rw [CMACBlockCode.secrecyLeakageRate_def]
    have hmi : mutualInfoRV (fun ω ↦ ω.2.1) (fun ω ↦ (ω.2.2.2.2.2, ω.2.2.2.1, ω.1))
        (C.jointMeasure W_par hMpos hMpos) = 0 := by
      rw [mutualInfoRV_def, hP, Measure.map_map (measurable_of_countable _)
        (measurable_of_countable g), pmf_uniformFintype_prod_toMeasure]
      let μ₀ := (PMF.uniformFintype (Fin (2 ^ n))).toMeasure
      let h₂ : Fin (2 ^ n) →
          (Fin n → ∀ _ : Fin 2, Bool) × (Fin n → ∀ _ : Fin 2, Bool) × Fin (2 ^ n) :=
        fun w₀ ↦ ((fun i j ↦ if j = 0 then false else e w₀ i), (fun _ _ ↦ false), w₀)
      change mutualInfo ((μ₀.prod μ₀).map ((Prod.map id h₂) ∘ Prod.swap)) = 0
      rw [← Measure.map_map (measurable_id.prodMap (measurable_of_countable h₂)) measurable_swap,
        Measure.prod_swap,
        ← Measure.map_prod_map μ₀ μ₀ measurable_id (measurable_of_countable h₂),
        Measure.map_id, mutualInfo_prod]
    rw [hmi]; simp [hε.le]

end MainTheorems

end Papers.arxiv_0910_4613

end
