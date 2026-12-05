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

public import PaperLib.InformationTheory.ChannelCapacity.LiangPoorCMAC
public import Papers.arxiv_0910_4613.DegradedChannel

/-!
# Operational Parallel CMAC-CM Adapter and Theorem 1 Achievability (Section II.B, Appendix A)

Connects the operational discrete memoryless CMAC-CM coding definitions in
`PaperLib.InformationTheory.ChannelCapacity.CMACConfidential` and
`PaperLib.InformationTheory.ChannelCapacity.LiangPoorCMAC` to **Theorem 1** (Section II.B &
Appendix A) of Ruoheng Liu, Yingbin Liang, and H. Vincent Poor,
*"Fading Cognitive Multiple-Access Channels With Confidential Messages"* (`arXiv:0910.4613v1`),
providing the operational parallel channel adapter, topological closedness, single-letter product
embedding, and operational achievability under standard Lean axioms. The operational converse,
**Theorem 1** and **Theorem 2** characterizations, and witness live in
`Papers.arxiv_0910_4613.ParallelOperationalConverse`.

## Main declarations

- `parallelCMACDiscreteChannel`, `parallelOperationalSecrecyRegion`: operational CMAC-CM channel
  adapter and secrecy rate region for an $L$-subchannel parallel CMAC-CM.
- `isClosed_parallelOperationalSecrecyRegion`: topological closedness of the operational secrecy
  capacity region in $\mathbb{R} \times \mathbb{R}$.
- `parallelSecrecyCapacityRegion_subset_cmacSingleLetterRegion`: product-distribution bridge
  embedding $\mathcal{C}_s^{[\mathrm{P}]}$ into `cmacSingleLetterRegion`.
- `parallelSecrecyCapacityRegion_subset_operational`,
  `closure_parallelSecrecyCapacityRegion_subset_operational`: Theorem 1 operational achievability
  via `InformationTheory.liangPoor_cmac_achievability` (standard Lean axioms).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0910_4613

/-! ### Section II.A–II.B: Operational Parallel CMAC-CM Adapter -/

section OperationalAdapter

variable {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type*}

/-- Adapts the parallel CMAC-CM transition kernel `parallelCMACChannel W` into a single-letter
channel map `((∀ j, X₁ j) × (∀ j, X₂ j)) → PMF ((∀ j, Y j) × (∀ j, Y₂ j))` separating
destination and user-2 output vectors. -/
def parallelCMACDiscreteChannel
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    ((∀ j, X₁ j) × (∀ j, X₂ j) → PMF ((∀ j, Y j) × (∀ j, Y₂ j))) :=
  fun x ↦ (parallelCMACChannel W x).map (fun yy₂ ↦ (fun j ↦ (yy₂ j).1, fun j ↦ (yy₂ j).2))

/-- Definitional unfolding of `parallelCMACDiscreteChannel`. -/
lemma parallelCMACDiscreteChannel_def
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    parallelCMACDiscreteChannel W =
      fun x ↦ (parallelCMACChannel W x).map (fun yy₂ ↦ (fun j ↦ (yy₂ j).1, fun j ↦ (yy₂ j).2)) :=
  by rfl

/-- Pointwise evaluation of `parallelCMACDiscreteChannel` as the product over subchannels. -/
@[simp]
theorem parallelCMACDiscreteChannel_apply
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j)))
    (x : (∀ j, X₁ j) × (∀ j, X₂ j)) (z : (∀ j, Y j) × (∀ j, Y₂ j)) :
    parallelCMACDiscreteChannel W x z = ∏ j : Fin L, W j (x.1 j, x.2 j) (z.1 j, z.2 j) := by
  classical
  rcases x with ⟨x₁, x₂⟩
  rw [parallelCMACDiscreteChannel_def, PMF.map_apply, tsum_eq_single (fun j ↦ (z.1 j, z.2 j))]
  · simp [parallelCMACChannel_apply W x₁ x₂]
  · intro yy₂ hne
    split_ifs with heq
    · exfalso; apply hne; funext j
      exact Prod.ext (congrFun (congrArg Prod.fst heq) j).symm
        (congrFun (congrArg Prod.snd heq) j).symm
    · rfl

/-- Operational secrecy capacity region of the $L$-subchannel discrete memoryless parallel CMAC-CM
`W`. -/
def parallelOperationalSecrecyRegion
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSpace (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSpace (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) : Set (ℝ × ℝ) :=
  operationalCMACSecrecyRegion (parallelCMACDiscreteChannel W)

/-- Definitional unfolding of `parallelOperationalSecrecyRegion`. -/
lemma parallelOperationalSecrecyRegion_def
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSpace (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSpace (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    parallelOperationalSecrecyRegion W =
      operationalCMACSecrecyRegion (parallelCMACDiscreteChannel W) := by rfl

/-- Membership characterization of `parallelOperationalSecrecyRegion`. -/
@[simp]
theorem mem_parallelOperationalSecrecyRegion_iff
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSpace (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSpace (Y₂ j)]
    {W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))} {R : ℝ × ℝ} :
    R ∈ parallelOperationalSecrecyRegion W ↔
      IsAchievableCMACRatePair (parallelCMACDiscreteChannel W) R.1 R.2 := by
  rw [parallelOperationalSecrecyRegion_def, mem_operationalCMACSecrecyRegion_iff]

/-- The operational secrecy capacity region of any parallel CMAC-CM is closed in `ℝ × ℝ`. -/
theorem isClosed_parallelOperationalSecrecyRegion
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSpace (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSpace (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    IsClosed (parallelOperationalSecrecyRegion W) := by
  rw [parallelOperationalSecrecyRegion_def]
  exact isClosed_operationalCMACSecrecyRegion (parallelCMACDiscreteChannel W)

end OperationalAdapter

/-! ### Appendix A: Product-Distribution Embedding into `cmacSingleLetterRegion` -/

section ProductEmbedding

private lemma shannonEntropyReal_prod {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    shannonEntropyReal (μ.prod ν) = shannonEntropyReal μ + shannonEntropyReal ν := by
  rw [shannonEntropyReal_eq_snd_add_condEntropyReal, Measure.snd_prod, condEntropyReal_prod,
    add_comm]

private lemma shannonEntropyReal_measure_pi :
    ∀ {L : ℕ} {α : Fin L → Type*} [∀ j, Fintype (α j)]
      [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
      (μ : ∀ j : Fin L, Measure (α j)) [∀ j, IsProbabilityMeasure (μ j)],
      shannonEntropyReal (Measure.pi μ) = ∑ j : Fin L, shannonEntropyReal (μ j)
  | 0, α, _, _, _, μ, _ => by
      have _ : Unique (∀ j : Fin 0, α j) := inferInstance
      have hdir : Measure.pi μ = Measure.dirac default := by
        refine Measure.ext_of_singleton fun x ↦ ?_
        rw [Subsingleton.elim x default, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_mem (Set.mem_singleton default),
          show ({default} : Set (∀ j : Fin 0, α j)) = Set.univ.pi fun _ ↦ Set.univ from by
            ext y; simp [Unique.eq_default y],
          Measure.pi_pi, Fintype.prod_empty]
        rfl
      rw [hdir, shannonEntropyReal_dirac, Finset.univ_eq_empty, Finset.sum_empty]
  | m + 1, α, _, _, _, μ, _ => by
      let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
        ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
      have hmap : (Measure.pi μ).map e =
          (μ (Fin.last m)).prod (Measure.pi fun j : Fin m ↦ μ j.castSucc) := by
        refine Measure.ext_of_singleton fun ⟨a, f⟩ ↦ ?_
        have hpre : e ⁻¹' {(a, f)} = Set.univ.pi fun k : Fin (m + 1) ↦ {e.symm (a, f) k} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
          exact ⟨fun hx k ↦ by rw [← hx, e.symm_apply_apply],
            fun hx ↦ by rw [← e.apply_symm_apply (a, f)]; exact congrArg e (funext hx)⟩
        rw [Measure.map_apply e.measurable (measurableSet_singleton _), hpre, Measure.pi_pi,
          Fin.prod_univ_castSucc, mul_comm, ← Set.singleton_prod_singleton, Measure.prod_prod]
        have hlast : e.symm (a, f) (Fin.last m) = a := by simp [e]
        have hcast : ∀ j : Fin m, e.symm (a, f) j.castSucc = f j := fun j ↦ by simp [e]
        rw [hlast]
        congr 1
        rw [show ({f} : Set (∀ j : Fin m, α j.castSucc)) = Set.univ.pi fun j ↦ {f j} by
          ext g; simp [funext_iff], Measure.pi_pi]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [hcast j]
      have ih := shannonEntropyReal_measure_pi (fun j : Fin m ↦ μ j.castSucc)
      rw [← shannonEntropyReal_map_equiv e, hmap, shannonEntropyReal_prod, ih,
        Fin.sum_univ_castSucc, add_comm]

private lemma map_pi_measure_pi {L : ℕ} {α β : Fin L → Type*}
    [∀ j, Finite (α j)] [∀ j, Finite (β j)]
    [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
    [∀ j, MeasurableSpace (β j)] [∀ j, MeasurableSingletonClass (β j)]
    (μ : ∀ j : Fin L, Measure (α j)) [∀ j, IsProbabilityMeasure (μ j)]
    (g : ∀ j : Fin L, α j → β j) :
    (Measure.pi μ).map (fun x j ↦ g j (x j)) = Measure.pi fun j ↦ (μ j).map (g j) := by
  have _ : ∀ j, Fintype (α j) := fun j ↦ Fintype.ofFinite (α j)
  have _ : ∀ j, Fintype (β j) := fun j ↦ Fintype.ofFinite (β j)
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hpre : (fun x (j : Fin L) ↦ g j (x j)) ⁻¹' {y} = Set.univ.pi fun j ↦ g j ⁻¹' {y j} := by
    ext x; simp [funext_iff]
  have hy : ({y} : Set (∀ j, β j)) = Set.univ.pi fun j ↦ {y j} := by ext z; simp [funext_iff]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre, Measure.pi_pi,
    hy, Measure.pi_pi]
  exact Finset.prod_congr rfl fun j _ ↦
    (Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)).symm

private lemma toMeasure_pmf_pi {L : ℕ} {α : Fin L → Type*}
    [∀ j, Finite (α j)] [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
    (p : ∀ j : Fin L, PMF (α j)) :
    (PMF.pi p).toMeasure = Measure.pi fun j ↦ (p j).toMeasure := by
  have _ : ∀ j, Fintype (α j) := fun j ↦ Fintype.ofFinite (α j)
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hx : ({x} : Set (∀ j, α j)) = Set.univ.pi fun j ↦ {x j} := by ext z; simp [funext_iff]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.pi_apply, hx,
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun j _ ↦
    (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)).symm

private lemma measurable_pi_map {L : ℕ} {α β : Fin L → Type*}
    [∀ j, Finite (α j)] [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
    [∀ j, MeasurableSpace (β j)] (g : ∀ j : Fin L, α j → β j) :
    Measurable (fun x : ∀ j, α j ↦ fun j ↦ g j (x j)) := by
  have _ : ∀ j, Fintype (α j) := fun j ↦ Fintype.ofFinite (α j)
  exact Measurable.of_eval fun j ↦ Measurable.of_discrete.comp (measurable_pi_apply j)

private lemma shannonEntropyRVReal_pi_comp {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α β : Fin L → Type*} [∀ j, Finite (α j)] [∀ j, Fintype (β j)]
    [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
    [∀ j, MeasurableSpace (β j)] [∀ j, MeasurableSingletonClass (β j)]
    {P : Measure Ω} {P_j : ∀ j : Fin L, Measure (α j)} [∀ j, IsProbabilityMeasure (P_j j)]
    {Φ : (∀ j, α j) ≃ᵐ Ω} (hP : P = (Measure.pi P_j).map Φ)
    (g : ∀ j : Fin L, α j → β j) :
    shannonEntropyRVReal (fun ω j ↦ g j (Φ.symm ω j)) P =
      ∑ j : Fin L, shannonEntropyRVReal (g j) (P_j j) := by
  have _ : ∀ j, Fintype (α j) := fun j ↦ Fintype.ofFinite (α j)
  have hm : Measurable (fun ω j ↦ g j (Φ.symm ω j)) :=
    (measurable_pi_map g).comp Φ.symm.measurable
  rw [shannonEntropyRVReal_def, hP, Measure.map_map hm Φ.measurable,
    show ((fun ω (j : Fin L) ↦ g j (Φ.symm ω j)) ∘ Φ) = fun x j ↦ g j (x j) from
      funext fun x ↦ funext fun j ↦ by simp,
    map_pi_measure_pi, shannonEntropyReal_measure_pi]
  rfl

private def prodPiEquiv {L : ℕ} {α β : Fin L → Type*} :
    ((∀ j, α j) × (∀ j, β j)) ≃ ∀ j, α j × β j where
  toFun ab j := (ab.1 j, ab.2 j)
  invFun f := (fun j ↦ (f j).1, fun j ↦ (f j).2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma condMutualInfoRVReal_pi_subchannel
    {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α U V W : Fin L → Type*}
    [∀ j, Finite (α j)] [∀ j, Fintype (U j)] [∀ j, Fintype (V j)] [∀ j, Fintype (W j)]
    [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
    [∀ j, MeasurableSpace (U j)] [∀ j, MeasurableSingletonClass (U j)]
    [∀ j, MeasurableSpace (V j)] [∀ j, MeasurableSingletonClass (V j)]
    [∀ j, MeasurableSpace (W j)] [∀ j, MeasurableSingletonClass (W j)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_j : ∀ j : Fin L, Measure (α j)} [∀ j, IsProbabilityMeasure (P_j j)]
    {Φ : (∀ j, α j) ≃ᵐ Ω} (hP : P = (Measure.pi P_j).map Φ)
    (u : ∀ j, α j → U j) (v : ∀ j, α j → V j) (w : ∀ j, α j → W j) :
    condMutualInfoRVReal (fun ω j ↦ u j (Φ.symm ω j)) (fun ω j ↦ v j (Φ.symm ω j))
        (fun ω j ↦ w j (Φ.symm ω j)) P =
      ∑ j : Fin L, condMutualInfoRVReal (u j) (v j) (w j) (P_j j) := by
  have _ : ∀ j, Fintype (α j) := fun j ↦ Fintype.ofFinite (α j)
  have heU : AEMeasurable (fun ω j ↦ u j (Φ.symm ω j)) P :=
    ((measurable_pi_map u).comp Φ.symm.measurable).aemeasurable
  have heV : AEMeasurable (fun ω j ↦ v j (Φ.symm ω j)) P :=
    ((measurable_pi_map v).comp Φ.symm.measurable).aemeasurable
  have heW : AEMeasurable (fun ω j ↦ w j (Φ.symm ω j)) P :=
    ((measurable_pi_map w).comp Φ.symm.measurable).aemeasurable
  let e1 : (∀ j, U j) × (∀ j, W j) ≃ᵐ ∀ j, U j × W j :=
    ⟨prodPiEquiv, Measurable.of_discrete, Measurable.of_discrete⟩
  let e2 : (∀ j, V j) × (∀ j, W j) ≃ᵐ ∀ j, V j × W j :=
    ⟨prodPiEquiv, Measurable.of_discrete, Measurable.of_discrete⟩
  let e3 : ((∀ j, U j) × (∀ j, V j)) × (∀ j, W j) ≃ᵐ ∀ j, (U j × V j) × W j :=
    ⟨(prodPiEquiv.prodCongr (Equiv.refl _)).trans prodPiEquiv,
      Measurable.of_discrete, Measurable.of_discrete⟩
  have h1 : shannonEntropyRVReal (fun ω ↦ (fun j ↦ u j (Φ.symm ω j), fun j ↦ w j (Φ.symm ω j)))
      P = ∑ j : Fin L, shannonEntropyRVReal (fun a ↦ (u j a, w j a)) (P_j j) := by
    rw [← shannonEntropyRVReal_comp_equiv e1 (heU.prodMk heW)]
    exact shannonEntropyRVReal_pi_comp hP fun j a ↦ (u j a, w j a)
  have h2 : shannonEntropyRVReal (fun ω ↦ (fun j ↦ v j (Φ.symm ω j), fun j ↦ w j (Φ.symm ω j)))
      P = ∑ j : Fin L, shannonEntropyRVReal (fun a ↦ (v j a, w j a)) (P_j j) := by
    rw [← shannonEntropyRVReal_comp_equiv e2 (heV.prodMk heW)]
    exact shannonEntropyRVReal_pi_comp hP fun j a ↦ (v j a, w j a)
  have h3 : shannonEntropyRVReal
      (fun ω ↦ ((fun j ↦ u j (Φ.symm ω j), fun j ↦ v j (Φ.symm ω j)),
        fun j ↦ w j (Φ.symm ω j))) P =
      ∑ j : Fin L, shannonEntropyRVReal (fun a ↦ ((u j a, v j a), w j a)) (P_j j) := by
    rw [← shannonEntropyRVReal_comp_equiv e3 ((heU.prodMk heV).prodMk heW)]
    exact shannonEntropyRVReal_pi_comp hP fun j a ↦ ((u j a, v j a), w j a)
  have h4 := shannonEntropyRVReal_pi_comp hP w
  rw [condMutualInfoRVReal_eq_joint heU heV heW, h1, h2, h3, h4]
  simp_rw [condMutualInfoRVReal_eq_joint Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma toReal_mutualInfoRV_pi_subchannel
    {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α U V : Fin L → Type*}
    [∀ j, Finite (α j)] [∀ j, Finite (U j)] [∀ j, Finite (V j)]
    [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
    [∀ j, MeasurableSpace (U j)] [∀ j, MeasurableSingletonClass (U j)]
    [∀ j, MeasurableSpace (V j)] [∀ j, MeasurableSingletonClass (V j)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_j : ∀ j : Fin L, Measure (α j)} [∀ j, IsProbabilityMeasure (P_j j)]
    {Φ : (∀ j, α j) ≃ᵐ Ω} (hP : P = (Measure.pi P_j).map Φ)
    (u : ∀ j, α j → U j) (v : ∀ j, α j → V j) :
    (mutualInfoRV (fun ω j ↦ u j (Φ.symm ω j)) (fun ω j ↦ v j (Φ.symm ω j)) P).toReal =
      ∑ j : Fin L, (mutualInfoRV (u j) (v j) (P_j j)).toReal := by
  have _ : ∀ j, Fintype (α j) := fun j ↦ Fintype.ofFinite (α j)
  have _ : ∀ j, Fintype (U j) := fun j ↦ Fintype.ofFinite (U j)
  have _ : ∀ j, Fintype (V j) := fun j ↦ Fintype.ofFinite (V j)
  have heU : AEMeasurable (fun ω j ↦ u j (Φ.symm ω j)) P :=
    ((measurable_pi_map u).comp Φ.symm.measurable).aemeasurable
  have heV : AEMeasurable (fun ω j ↦ v j (Φ.symm ω j)) P :=
    ((measurable_pi_map v).comp Φ.symm.measurable).aemeasurable
  let e : (∀ j, U j) × (∀ j, V j) ≃ᵐ ∀ j, U j × V j :=
    ⟨prodPiEquiv, Measurable.of_discrete, Measurable.of_discrete⟩
  have h1 := shannonEntropyRVReal_pi_comp hP u
  have h2 := shannonEntropyRVReal_pi_comp hP v
  have h3 : shannonEntropyRVReal (fun ω ↦ (fun j ↦ u j (Φ.symm ω j), fun j ↦ v j (Φ.symm ω j)))
      P = ∑ j : Fin L, shannonEntropyRVReal (fun a ↦ (u j a, v j a)) (P_j j) := by
    rw [← shannonEntropyRVReal_comp_equiv e (heU.prodMk heV)]
    exact shannonEntropyRVReal_pi_comp hP fun j a ↦ (u j a, v j a)
  rw [toReal_mutualInfoRV_eq_add_sub_joint heU heV, h1, h2, h3]
  simp_rw [toReal_mutualInfoRV_eq_add_sub_joint Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, Finset.sum_sub_distrib, Finset.sum_add_distrib]

universe u in
/-- **Appendix A Product-Distribution Embedding** (standard Lean axioms only): every rate pair in
the parallel single-letter capacity region `parallelSecrecyCapacityRegion W` belongs to the
single-letter Liang–Poor region `cmacSingleLetterRegion (parallelCMACDiscreteChannel W)` via
product auxiliary random variables across the $L$ subchannels. -/
theorem parallelSecrecyCapacityRegion_subset_cmacSingleLetterRegion
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Finite (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSingletonClass (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    parallelSecrecyCapacityRegion W ⊆ cmacSingleLetterRegion (parallelCMACDiscreteChannel W) := by
  have _ : ∀ j, Fintype (X₁ j) := fun j ↦ Fintype.ofFinite (X₁ j)
  rintro R ⟨hR₀, hR₁, Q, U, hFQ, hFU, hMQ, hSQ, hMU, hSU, pQX₂, pU, pX₁, hsec, hcom⟩
  rw [cmacSingleLetterRegion_def]
  let Q_prod : Type u := ∀ j : Fin L, Q j
  let U_prod : Type u := ∀ j : Fin L, U j
  let pQX₂_prod : PMF (Q_prod × ∀ j, X₂ j) :=
    (PMF.pi pQX₂).map (fun qx₂ ↦ (fun j ↦ (qx₂ j).1, fun j ↦ (qx₂ j).2))
  let pU_prod : Q_prod → PMF U_prod := fun q ↦ PMF.pi fun j ↦ pU j (q j)
  let pX₁_prod : U_prod → PMF (∀ j, X₁ j) := fun u ↦ PMF.pi fun j ↦ pX₁ j (u j)
  refine ⟨hR₀, hR₁, Q_prod, U_prod, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, pQX₂_prod, pU_prod, pX₁_prod, ?_⟩
  let Ω_j (j : Fin L) := Q j × U j × X₁ j × X₂ j × Y j × Y₂ j
  let Ω_prod := Q_prod × U_prod × (∀ j, X₁ j) × (∀ j, X₂ j) × (∀ j, Y j) × (∀ j, Y₂ j)
  let Φ_equiv : (∀ j : Fin L, Ω_j j) ≃ Ω_prod :=
    { toFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2.1, fun j ↦ (f j).2.2.1,
        fun j ↦ (f j).2.2.2.1, fun j ↦ (f j).2.2.2.2.1, fun j ↦ (f j).2.2.2.2.2)
      invFun := fun ω j ↦ (ω.1 j, ω.2.1 j, ω.2.2.1 j, ω.2.2.2.1 j,
        ω.2.2.2.2.1 j, ω.2.2.2.2.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let Φ : (∀ j : Fin L, Ω_j j) ≃ᵐ Ω_prod :=
    ⟨Φ_equiv, Measurable.of_discrete, Measurable.of_discrete⟩
  let p_j : ∀ j : Fin L, PMF (Ω_j j) := fun j ↦ subchannelJointPMF (pQX₂ j) (pU j) (pX₁ j) (W j)
  let P_j : ∀ j : Fin L, Measure (Ω_j j) := fun j ↦ (p_j j).toMeasure
  let P : Measure Ω_prod :=
    cmacSingleLetterMeasure pQX₂_prod pU_prod pX₁_prod (parallelCMACDiscreteChannel W)
  have hpmf_eq :
      cmacSingleLetterPMF pQX₂_prod pU_prod pX₁_prod (parallelCMACDiscreteChannel W) =
        (PMF.pi p_j).map Φ := by
    ext ω
    rw [cmacSingleLetterPMF_apply]
    conv_rhs => rw [PMF.map_apply]
    rw [tsum_eq_single (Φ.symm ω)]
    · split_ifs with h
      swap
      · exact False.elim (h (Φ.apply_symm_apply ω).symm)
      have hpQX₂ : pQX₂_prod (ω.1, ω.2.2.2.1) = ∏ j : Fin L, pQX₂ j (ω.1 j, ω.2.2.2.1 j) := by
        dsimp only [pQX₂_prod]
        rw [PMF.map_apply, tsum_eq_single (fun j ↦ (ω.1 j, ω.2.2.2.1 j))]
        · simp [PMF.pi_apply]
        · intro qx₂ hne
          split_ifs with heq
          · exfalso; apply hne; funext j
            exact Prod.ext (congrFun (congrArg Prod.fst heq) j).symm
              (congrFun (congrArg Prod.snd heq) j).symm
          · rfl
      rw [hpQX₂, show pU_prod ω.1 ω.2.1 = ∏ j : Fin L, pU j (ω.1 j) (ω.2.1 j) from
          PMF.pi_apply _ _,
        show pX₁_prod ω.2.1 ω.2.2.1 = ∏ j : Fin L, pX₁ j (ω.2.1 j) (ω.2.2.1 j) from
          PMF.pi_apply _ _,
        parallelCMACDiscreteChannel_apply, PMF.pi_apply]
      simp_rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ (subchannelJointPMF_apply (pQX₂ j) (pU j) (pX₁ j)
        (W j) (ω.1 j) (ω.2.1 j) (ω.2.2.1 j) (ω.2.2.2.1 j) (ω.2.2.2.2.1 j) (ω.2.2.2.2.2 j)).symm
    · intro f hne; split_ifs with heq
      · exact False.elim (hne (Φ.eq_symm_apply.mpr heq.symm))
      · rfl
  have hP_eq : P = (Measure.pi P_j).map Φ := by
    dsimp only [P]
    rw [cmacSingleLetterMeasure_def, hpmf_eq,
      ← PMF.toMeasure_map (Φ : (∀ j, Ω_j j) → Ω_prod) (PMF.pi p_j) Φ.measurable,
      toMeasure_pmf_pi p_j]
  let eX₂Q : (∀ j, X₂ j) × (∀ j, Q j) ≃ᵐ ∀ j, X₂ j × Q j :=
    ⟨prodPiEquiv, Measurable.of_discrete, Measurable.of_discrete⟩
  have hIY : condMutualInfoRVReal (fun ω : Ω_prod ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.1)
      (fun ω ↦ (ω.2.2.2.1, ω.1)) P =
      ∑ j : Fin L, condMutualInfoRVReal rvU rvY (fun ω ↦ (rvX₂ ω, rvQ ω)) (P_j j) := by
    rw [condMutualInfoRVReal_eq_of_mutual_comp (P := P)
      (U := fun ω : Ω_prod ↦ ω.2.1) (Y_rv := fun ω ↦ ω.2.2.2.2.1)
      (V₁ := fun ω ↦ (ω.2.2.2.1, ω.1))
      (V₂ := fun ω j ↦ (rvX₂ (Φ.symm ω j), rvQ (Φ.symm ω j)))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      eX₂Q eX₂Q.symm (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact condMutualInfoRVReal_pi_subchannel hP_eq (fun _ ↦ rvU) (fun _ ↦ rvY)
      (fun _ ω ↦ (rvX₂ ω, rvQ ω))
  have hIY₂ : condMutualInfoRVReal (fun ω : Ω_prod ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
      (fun ω ↦ (ω.2.2.2.1, ω.1)) P =
      ∑ j : Fin L, condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) (P_j j) := by
    rw [condMutualInfoRVReal_eq_of_mutual_comp (P := P)
      (U := fun ω : Ω_prod ↦ ω.2.1) (Y_rv := fun ω ↦ ω.2.2.2.2.2)
      (V₁ := fun ω ↦ (ω.2.2.2.1, ω.1))
      (V₂ := fun ω j ↦ (rvX₂ (Φ.symm ω j), rvQ (Φ.symm ω j)))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      eX₂Q eX₂Q.symm (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact condMutualInfoRVReal_pi_subchannel hP_eq (fun _ ↦ rvU) (fun _ ↦ rvY₂)
      (fun _ ω ↦ (rvX₂ ω, rvQ ω))
  have hIsum : (mutualInfoRV (fun ω : Ω_prod ↦ (ω.2.1, ω.2.2.2.1, ω.1))
      (fun ω ↦ ω.2.2.2.2.1) P).toReal =
      ∑ j : Fin L, (mutualInfoRV (fun ω ↦ (rvU ω, rvX₂ ω, rvQ ω)) rvY (P_j j)).toReal := by
    let eUX₂Q : (∀ j, U j) × (∀ j, X₂ j) × (∀ j, Q j) ≃ᵐ ∀ j, U j × X₂ j × Q j :=
      ⟨((Equiv.refl _).prodCongr prodPiEquiv).trans prodPiEquiv,
        Measurable.of_discrete, Measurable.of_discrete⟩
    rw [mutualInfoRV_eq_of_mutual_comp (P := P)
      (Y_rv := fun ω : Ω_prod ↦ ω.2.2.2.2.1)
      (V₁ := fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1))
      (V₂ := fun ω j ↦ (rvU (Φ.symm ω j), rvX₂ (Φ.symm ω j), rvQ (Φ.symm ω j)))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable eUX₂Q eUX₂Q.symm
      eUX₂Q.measurable eUX₂Q.symm.measurable (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact toReal_mutualInfoRV_pi_subchannel hP_eq (fun _ ω ↦ (rvU ω, rvX₂ ω, rvQ ω))
      (fun _ ↦ rvY)
  dsimp only [P] at hIY hIY₂ hIsum ⊢
  rw [hIY, hIY₂, hIsum]
  refine ⟨?_, ?_⟩
  · simp_rw [← Finset.sum_sub_distrib]
    exact hsec
  · simp_rw [← Finset.sum_sub_distrib]
    have hsum_eq : ∑ j : Fin L,
        ((mutualInfoRV (fun ω ↦ (rvU ω, rvX₂ ω, rvQ ω)) rvY (P_j j)).toReal -
          condMutualInfoRVReal rvU rvY₂ (fun ω ↦ (rvX₂ ω, rvQ ω)) (P_j j)) =
        ∑ j : Fin L, (subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j) +
          subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [subchannelSecrecyRate_add_subchannelCommonRate, subchannelSumRate_def]; rfl
    rw [hsum_eq, Finset.sum_add_distrib]
    linarith

end ProductEmbedding

/-! ### Theorem 1 Achievability -/

section Achievability

universe u in
/-- **Theorem 1 Achievability** (Section II.B & Appendix A): every rate pair in
`parallelSecrecyCapacityRegion W` belongs to `parallelOperationalSecrecyRegion W`, via
`parallelSecrecyCapacityRegion_subset_cmacSingleLetterRegion` and
`InformationTheory.liangPoor_cmac_achievability`. -/
theorem parallelSecrecyCapacityRegion_subset_operational
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Finite (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSingletonClass (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    parallelSecrecyCapacityRegion W ⊆ parallelOperationalSecrecyRegion W := by
  have _ : ∀ j, Fintype (X₁ j) := fun j ↦ Fintype.ofFinite (X₁ j)
  rw [parallelOperationalSecrecyRegion_def]
  exact (parallelSecrecyCapacityRegion_subset_cmacSingleLetterRegion W).trans
    (liangPoor_cmac_achievability (parallelCMACDiscreteChannel W))

universe u in
/-- **Theorem 1 Closure Achievability** (Section II.B & Appendix A): the closure of
`parallelSecrecyCapacityRegion W` is contained in `parallelOperationalSecrecyRegion W`. -/
theorem closure_parallelSecrecyCapacityRegion_subset_operational
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Finite (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSingletonClass (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    closure (parallelSecrecyCapacityRegion W) ⊆ parallelOperationalSecrecyRegion W :=
  (isClosed_parallelOperationalSecrecyRegion W).closure_subset_iff.mpr
    (parallelSecrecyCapacityRegion_subset_operational W)

end Achievability

end Papers.arxiv_0910_4613

end
