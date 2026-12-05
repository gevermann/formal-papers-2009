module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhafer Malouche, Bala Rajaratnam, "Gaussian
   Covariance faithful Markov Trees", arXiv:0912.2407v1, https://arxiv.org/abs/0912.2407. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.GraphicalModel.Gaussian
public import Papers.arxiv_0912_2407.PathInverse

import Mathlib.Probability.Kernel.CompProdEqIff
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving

/-!
# Concentration and Covariance Graphs, Global Markov Equivalence, and Gaussian Factorization

Formalizes Section 1, Section 3, and the Gaussian factorization lemmas of Section 4 of
Dhafer Malouche and Bala Rajaratnam, *"Gaussian Covariance faithful Markov Trees"*
(`arXiv:0912.2407v1`, December 14, 2009).

## Main declarations

- `Papers.arxiv_0912_2407.IsPairwiseDisjoint`: pairwise disjointness of a vertex triplet
  `(A, B, S)`.
- `Papers.arxiv_0912_2407.concentrationGraph` (Eq. (1)) and
  `Papers.arxiv_0912_2407.covarianceGraph` (Eq. (2)).
- `Papers.arxiv_0912_2407.SatisfiesConcentrationIntersection` (Eq. (3)),
  `Papers.arxiv_0912_2407.IsConcentrationGlobalMarkov` (Eq. (4)),
  `Papers.arxiv_0912_2407.IsConcentrationFaithful` (Eq. (7)).
- `Papers.arxiv_0912_2407.SatisfiesCovarianceIntersection` (Eq. (5)),
  `Papers.arxiv_0912_2407.IsCovarianceGlobalMarkov` (Eq. (6)),
  `Papers.arxiv_0912_2407.IsCovarianceGlobalMarkovAlt`,
  `Papers.arxiv_0912_2407.isCovarianceGlobalMarkov_iff_alt` (Proposition 2),
  `Papers.arxiv_0912_2407.IsCovarianceFaithful` (Eq. (8)),
  `Papers.arxiv_0912_2407.IsCovarianceFaithfulAlt` (Definition 6),
  `Papers.arxiv_0912_2407.isCovarianceFaithful_iff_alt`.
- `Papers.arxiv_0912_2407.concentrationGraph_multivariateGaussian_eq` and
  `Papers.arxiv_0912_2407.covarianceGraph_multivariateGaussian_eq`: identification of Gaussian
  concentration and covariance graphs with `supportGraph S⁻¹` and `supportGraph S`.
- `Papers.arxiv_0912_2407.blockCondIndep_pair_multivariateGaussian_iff_submatrix_inv_eq_zero`:
  reduction of pairwise conditional independence `X_u ⊥ X_v | X_C` to `(S_{u,v ∪ C})⁻¹ u v = 0`.
- `Papers.arxiv_0912_2407.blockCondIndep_multivariateGaussian_iff_forall_pair`
  (Eqs. (13) and (15)).
- `Papers.arxiv_0912_2407.satisfiesCovarianceIntersection_multivariateGaussian`,
  `Papers.arxiv_0912_2407.isCovarianceGlobalMarkovAlt_multivariateGaussian`, and
  `Papers.arxiv_0912_2407.isCovarianceGlobalMarkov_multivariateGaussian`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_0912_2407

/-! ### 1. Pairwise Disjoint Triplets and Set Complementation -/

section SetHelpers

variable {V : Type*}

/-- A triplet `(A, B, S)` of subsets of `V` is pairwise disjoint. -/
def IsPairwiseDisjoint (A B S : Set V) : Prop :=
  Disjoint A B ∧ Disjoint A S ∧ Disjoint B S

/-- Definitional equality for `IsPairwiseDisjoint`. -/
lemma isPairwiseDisjoint_def (A B S : Set V) :
    IsPairwiseDisjoint A B S = (Disjoint A B ∧ Disjoint A S ∧ Disjoint B S) := rfl

/-- Characterization of `IsPairwiseDisjoint`. -/
@[simp, grind =]
lemma isPairwiseDisjoint_iff {A B S : Set V} :
    IsPairwiseDisjoint A B S ↔ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S := Iff.rfl

/-- Symmetry of `IsPairwiseDisjoint` in its first two arguments. -/
lemma IsPairwiseDisjoint.symm_left {A B S : Set V} (h : IsPairwiseDisjoint A B S) :
    IsPairwiseDisjoint B A S :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- If `(A, B, S)` is pairwise disjoint, then `(A, B, V \ (A ∪ B ∪ S))` is also pairwise
disjoint. -/
lemma IsPairwiseDisjoint.compl_union {A B S : Set V} (h : IsPairwiseDisjoint A B S) :
    IsPairwiseDisjoint A B (Set.univ \ (A ∪ B ∪ S)) := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxA hxC
    exact hxC.2 (Or.inl (Or.inl hxA))
  · rw [Set.disjoint_left]
    intro x hxB hxC
    exact hxC.2 (Or.inl (Or.inr hxB))

/-- Double complementation identity from the proof of Proposition 2:
for pairwise disjoint `(A, B, S)`, `V \ (A ∪ B ∪ (V \ (A ∪ B ∪ S))) = S`. -/
lemma sdiff_union_sdiff_union_eq {A B S : Set V} (h : IsPairwiseDisjoint A B S) :
    Set.univ \ (A ∪ B ∪ (Set.univ \ (A ∪ B ∪ S))) = S := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, not_or, not_and, not_not]
  constructor
  · rintro ⟨⟨hxA, hxB⟩, hS⟩
    exact hS ⟨hxA, hxB⟩
  · intro hxS
    have hxA : x ∉ A := fun hxA ↦ Set.disjoint_left.mp h.2.1 hxA hxS
    have hxB : x ∉ B := fun hxB ↦ Set.disjoint_left.mp h.2.2 hxB hxS
    exact ⟨⟨hxA, hxB⟩, fun _ ↦ hxS⟩

end SetHelpers

/-! ### 2. Concentration and Covariance Graphs, Global Markov, and Faithfulness -/

section GraphicalDefinitions

variable {V Ω : Type*} [MeasurableSpace Ω]

/-- **Concentration graph (Eq. (1))**: the undirected graph on `V` where distinct
vertices `u ≠ v` are adjacent iff `X_u` and `X_v` are not conditionally independent given
`X_{V \ {u, v}}`. -/
def concentrationGraph (X : V → Ω → ℝ) (P : Measure Ω) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ blockCondIndep X P {u} {v} (Set.univ \ ({u, v} : Set V))
  symm := ⟨fun u v h ↦ ⟨h.1.symm, fun hci ↦ by
    have hcomm : ({v, u} : Set V) = {u, v} := Set.pair_comm v u
    rw [hcomm] at hci
    exact h.2 hci.symm⟩⟩
  loopless := ⟨fun v h ↦ h.1 rfl⟩

/-- Definitional equality for adjacency in `concentrationGraph`. -/
lemma concentrationGraph_adj (X : V → Ω → ℝ) (P : Measure Ω) (u v : V) :
    (concentrationGraph X P).Adj u v ↔
      u ≠ v ∧ ¬ blockCondIndep X P {u} {v} (Set.univ \ ({u, v} : Set V)) := Iff.rfl

/-- Non-adjacency characterization (Eq. (1)) for distinct vertices in `concentrationGraph`. -/
lemma not_concentrationGraph_adj_iff (X : V → Ω → ℝ) (P : Measure Ω) {u v : V} (huv : u ≠ v) :
    ¬ (concentrationGraph X P).Adj u v ↔
      blockCondIndep X P {u} {v} (Set.univ \ ({u, v} : Set V)) := by
  simp [concentrationGraph_adj, huv]

/-- **Covariance graph (Eq. (2))**: the undirected graph on `V` where distinct
vertices `u ≠ v` are adjacent iff `X_u` and `X_v` are not marginally independent (`X_u ⊥ X_v`). -/
def covarianceGraph (X : V → Ω → ℝ) (P : Measure Ω) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ blockCondIndep X P {u} {v} ∅
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hci ↦ h.2 hci.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality for adjacency in `covarianceGraph`. -/
lemma covarianceGraph_adj (X : V → Ω → ℝ) (P : Measure Ω) (u v : V) :
    (covarianceGraph X P).Adj u v ↔ u ≠ v ∧ ¬ blockCondIndep X P {u} {v} ∅ := Iff.rfl

/-- Non-adjacency characterization (Eq. (2)) for distinct vertices in `covarianceGraph`. -/
lemma not_covarianceGraph_adj_iff (X : V → Ω → ℝ) (P : Measure Ω) {u v : V} (huv : u ≠ v) :
    ¬ (covarianceGraph X P).Adj u v ↔ blockCondIndep X P {u} {v} ∅ := by
  simp [covarianceGraph_adj, huv]

/-- **Concentration intersection property (Eq. (3))**: for pairwise disjoint
`(A, B, C, D)`, `X_A ⊥ X_B | X_{C ∪ D}` and `X_A ⊥ X_C | X_{B ∪ D}` imply
`X_A ⊥ X_{B ∪ C} | X_D`. -/
def SatisfiesConcentrationIntersection (X : V → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ A B C D : Set V,
    Disjoint A B → Disjoint A C → Disjoint A D →
    Disjoint B C → Disjoint B D → Disjoint C D →
    blockCondIndep X P A B (C ∪ D) → blockCondIndep X P A C (B ∪ D) →
    blockCondIndep X P A (B ∪ C) D

/-- **Concentration global Markov property (Eq. (4))**: for pairwise disjoint
`(A, B, S)`, if `S` separates `A` and `B` in `G`, then `X_A ⊥ X_B | X_S`. -/
def IsConcentrationGlobalMarkov (X : V → Ω → ℝ) (P : Measure Ω) (G : SimpleGraph V) : Prop :=
  ∀ A B S : Set V, IsPairwiseDisjoint A B S → G.SetSeparates A B S → blockCondIndep X P A B S

/-- **Concentration faithfulness (Eq. (7))**: for pairwise disjoint `(A, B, S)`,
`S` separates `A` and `B` in `G` iff `X_A ⊥ X_B | X_S`. -/
def IsConcentrationFaithful (X : V → Ω → ℝ) (P : Measure Ω) (G : SimpleGraph V) : Prop :=
  ∀ A B S : Set V, IsPairwiseDisjoint A B S → (G.SetSeparates A B S ↔ blockCondIndep X P A B S)

/-- **Covariance intersection property (Eq. (5))**: for pairwise disjoint
`(A, B, C)`, marginal independences `X_A ⊥ X_B` and `X_A ⊥ X_C` imply `X_A ⊥ X_{B ∪ C}`. -/
def SatisfiesCovarianceIntersection (X : V → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ A B C : Set V, IsPairwiseDisjoint A B C →
    blockCondIndep X P A B ∅ → blockCondIndep X P A C ∅ → blockCondIndep X P A (B ∪ C) ∅

/-- **Covariance global Markov property (Eq. (6))**: for pairwise disjoint
`(A, B, S)`, if `V \ (A ∪ B ∪ S)` separates `A` and `B` in `G₀`, then `X_A ⊥ X_B | X_S`. -/
def IsCovarianceGlobalMarkov (X : V → Ω → ℝ) (P : Measure Ω) (G₀ : SimpleGraph V) : Prop :=
  ∀ A B S : Set V, IsPairwiseDisjoint A B S →
    G₀.SetSeparates A B (Set.univ \ (A ∪ B ∪ S)) → blockCondIndep X P A B S

/-- **Dual covariance global Markov formulation (Proposition 2(ii))**: for
pairwise disjoint `(A, B, S)`, if `S` separates `A` and `B` in `G₀`, then
`X_A ⊥ X_B | X_{V \ (A ∪ B ∪ S)}`. -/
def IsCovarianceGlobalMarkovAlt (X : V → Ω → ℝ) (P : Measure Ω) (G₀ : SimpleGraph V) : Prop :=
  ∀ A B S : Set V, IsPairwiseDisjoint A B S →
    G₀.SetSeparates A B S → blockCondIndep X P A B (Set.univ \ (A ∪ B ∪ S))

/-- **Proposition 2**: the two formulations of the covariance global
Markov property are equivalent via the complementation involution `S ↦ V \ (A ∪ B ∪ S)`. -/
theorem isCovarianceGlobalMarkov_iff_alt (X : V → Ω → ℝ) (P : Measure Ω) (G₀ : SimpleGraph V) :
    IsCovarianceGlobalMarkov X P G₀ ↔ IsCovarianceGlobalMarkovAlt X P G₀ := by
  constructor
  · intro hGM A B S hdisj hsep
    have hdisj' := hdisj.compl_union
    have hsep' : G₀.SetSeparates A B (Set.univ \ (A ∪ B ∪ (Set.univ \ (A ∪ B ∪ S)))) := by
      rwa [sdiff_union_sdiff_union_eq hdisj]
    exact hGM A B (Set.univ \ (A ∪ B ∪ S)) hdisj' hsep'
  · intro hGMAlt A B S hdisj hsep
    have hdisj' := hdisj.compl_union
    have hci := hGMAlt A B (Set.univ \ (A ∪ B ∪ S)) hdisj' hsep
    rwa [sdiff_union_sdiff_union_eq hdisj] at hci

/-- **Covariance faithfulness (Eq. (8))**: for pairwise disjoint `(A, B, S)`,
`V \ (A ∪ B ∪ S)` separates `A` and `B` in `G₀` iff `X_A ⊥ X_B | X_S`. -/
def IsCovarianceFaithful (X : V → Ω → ℝ) (P : Measure Ω) (G₀ : SimpleGraph V) : Prop :=
  ∀ A B S : Set V, IsPairwiseDisjoint A B S →
    (G₀.SetSeparates A B (Set.univ \ (A ∪ B ∪ S)) ↔ blockCondIndep X P A B S)

/-- **Dual covariance faithfulness (Definition 6)**: for pairwise disjoint `(A, B, S)`,
`S` separates `A` and `B` in `G₀` iff `X_A ⊥ X_B | X_{V \ (A ∪ B ∪ S)}`. -/
def IsCovarianceFaithfulAlt (X : V → Ω → ℝ) (P : Measure Ω) (G₀ : SimpleGraph V) : Prop :=
  ∀ A B S : Set V, IsPairwiseDisjoint A B S →
    (G₀.SetSeparates A B S ↔ blockCondIndep X P A B (Set.univ \ (A ∪ B ∪ S)))

/-- **Equivalence of covariance faithfulness formulations (Definition 6 / Proposition 2)**:
`IsCovarianceFaithful` and `IsCovarianceFaithfulAlt` are equivalent via
`S ↦ V \ (A ∪ B ∪ S)`. -/
theorem isCovarianceFaithful_iff_alt (X : V → Ω → ℝ) (P : Measure Ω) (G₀ : SimpleGraph V) :
    IsCovarianceFaithful X P G₀ ↔ IsCovarianceFaithfulAlt X P G₀ := by
  constructor
  · intro hF A B S hdisj
    have hdisj' := hdisj.compl_union
    have h := hF A B (Set.univ \ (A ∪ B ∪ S)) hdisj'
    rwa [sdiff_union_sdiff_union_eq hdisj] at h
  · intro hFAlt A B S hdisj
    have hdisj' := hdisj.compl_union
    have h := hFAlt A B (Set.univ \ (A ∪ B ∪ S)) hdisj'
    rwa [sdiff_union_sdiff_union_eq hdisj] at h

end GraphicalDefinitions

/-! ### 3. Gaussian Concentration and Covariance Graphs and Marginalization -/

section GaussianProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Section 3.1 (Eq. (1))**: for a nondegenerate multivariate Gaussian
`multivariateGaussian m S` (`S.PosDef`), the concentration graph equals `supportGraph S⁻¹`. -/
theorem concentrationGraph_multivariateGaussian_eq (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosDef) :
    concentrationGraph (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S) =
      supportGraph S⁻¹ := by
  ext u v
  simp only [concentrationGraph_adj, supportGraph_adj, ne_eq]
  refine and_congr_right fun huv ↦ ?_
  rw [blockCondIndep_multivariateGaussian_pair_iff_prec_eq_zero m hS huv]
  have hsymm : S⁻¹ v u = S⁻¹ u v := by
    simpa using hS.inv.isHermitian.apply u v
  simp [hsymm]

private lemma subsigmaCondIndep_bot_iff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (P : @Measure Ω mΩ) [IsProbabilityMeasure P] :
    SubsigmaCondIndep (⊥ : MeasurableSpace Ω) m₁ m₂ P ↔ Indep m₁ m₂ P := by
  have hbot : ∀ (f : Ω → ℝ) (x : Ω), P[f | (⊥ : MeasurableSpace Ω)] x = ∫ y, f y ∂P := by
    intro f x
    have hconst : ∀ y : Ω, P[f | (⊥ : MeasurableSpace Ω)] y = P[f | (⊥ : MeasurableSpace Ω)] x := by
      intro y
      have hset : MeasurableSet[(⊥ : MeasurableSpace Ω)]
          ((P[f | (⊥ : MeasurableSpace Ω)]) ⁻¹' {P[f | (⊥ : MeasurableSpace Ω)] x}) :=
        (stronglyMeasurable_condExp (μ := P) (m := (⊥ : MeasurableSpace Ω)) (f := f)).measurable
          (measurableSet_singleton _)
      rcases MeasurableSpace.measurableSet_bot_iff.mp hset with hemp | huniv
      · exact (Set.eq_empty_iff_forall_notMem.mp hemp x rfl).elim
      · have hy : y ∈ (P[f | (⊥ : MeasurableSpace Ω)]) ⁻¹' {P[f | (⊥ : MeasurableSpace Ω)] x} :=
          huniv ▸ Set.mem_univ y
        exact hy
    calc P[f | (⊥ : MeasurableSpace Ω)] x
        = ∫ y, P[f | (⊥ : MeasurableSpace Ω)] y ∂P := by
          simp_rw [hconst]
          simp
      _ = ∫ y, f y ∂P := integral_condExp bot_le
  rw [subsigmaCondIndep_iff, ProbabilityTheory.Indep_iff m₁ m₂ P]
  constructor
  · intro h t₁ t₂ ht₁ ht₂
    have hae : ∀ᵐ x ∂P, (P (t₁ ∩ t₂)).toReal = (P t₁ * P t₂).toReal := by
      filter_upwards [h ht₁ ht₂] with x hx
      have hx' : P[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | (⊥ : MeasurableSpace Ω)] x =
          (P[t₁.indicator (fun _ ↦ (1 : ℝ)) | (⊥ : MeasurableSpace Ω)] *
            P[t₂.indicator (fun _ ↦ (1 : ℝ)) | (⊥ : MeasurableSpace Ω)]) x := hx
      simp only [Pi.mul_apply, hbot,
        integral_indicator_const (1 : ℝ) (hm₁ _ ht₁),
        integral_indicator_const (1 : ℝ) (hm₂ _ ht₂),
        integral_indicator_const (1 : ℝ) ((hm₁ _ ht₁).inter (hm₂ _ ht₂)),
        smul_eq_mul, mul_one, Measure.real, ENNReal.toReal_mul] at hx' ⊢
      exact hx'
    obtain ⟨_, hconst_eq⟩ := hae.exists
    have hne1 : P (t₁ ∩ t₂) ≠ ⊤ := measure_ne_top P _
    have hne2 : P t₁ * P t₂ ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)
    exact (ENNReal.toReal_eq_toReal_iff (x := P (t₁ ∩ t₂)) (y := P t₁ * P t₂)).mp hconst_eq
      |>.resolve_right (by simp [hne1, hne2])
  · intro h t₁ ht₁ t₂ ht₂
    filter_upwards with x
    have hmul : (P (t₁ ∩ t₂)).toReal = (P t₁).toReal * (P t₂).toReal := by
      rw [h t₁ t₂ ht₁ ht₂, ENNReal.toReal_mul]
    simp only [Pi.mul_apply, hbot,
      integral_indicator_const (1 : ℝ) (hm₁ _ ht₁),
      integral_indicator_const (1 : ℝ) (hm₂ _ ht₂),
      integral_indicator_const (1 : ℝ) ((hm₁ _ ht₁).inter (hm₂ _ ht₂)),
      smul_eq_mul, mul_one, Measure.real]
    exact hmul

/-- Marginal independence `blockCondIndep _ (multivariateGaussian m S) {u} {v} ∅` coincides with
`S u v = 0`. -/
theorem blockCondIndep_pair_empty_multivariateGaussian_iff (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (u v : V) :
    blockCondIndep (fun w (x : EuclideanSpace ℝ V) ↦ x w) (multivariateGaussian m S) {u} {v} ∅ ↔
      S u v = 0 := by
  have hsu : blockSigma (fun w (x : EuclideanSpace ℝ V) ↦ x w) {u} =
      MeasurableSpace.comap (fun x : EuclideanSpace ℝ V ↦ x u) inferInstance := by
    simp [blockSigma_def]
  have hsv : blockSigma (fun w (x : EuclideanSpace ℝ V) ↦ x w) {v} =
      MeasurableSpace.comap (fun x : EuclideanSpace ℝ V ↦ x v) inferInstance := by
    simp [blockSigma_def]
  have hemp : blockSigma (fun w (x : EuclideanSpace ℝ V) ↦ x w) (∅ : Set V) = ⊥ := by
    simp [blockSigma_def]
  rw [blockCondIndep_iff, hsu, hsv, hemp]
  refine (subsigmaCondIndep_bot_iff
      ((by fun_prop : Measurable fun x : EuclideanSpace ℝ V ↦ x u).comap_le)
      ((by fun_prop : Measurable fun x : EuclideanSpace ℝ V ↦ x v).comap_le)
      (multivariateGaussian m S)).trans ?_
  exact indepFun_eval_multivariateGaussian_iff_cov_eq_zero m hS u v

/-- **Section 3.2 (Eq. (2))**: for a multivariate Gaussian `multivariateGaussian m S`
(`S.PosSemidef`), the covariance graph equals `supportGraph S`. -/
theorem covarianceGraph_multivariateGaussian_eq (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) :
    covarianceGraph (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S) =
      supportGraph S := by
  ext u v
  simp only [covarianceGraph_adj, supportGraph_adj, ne_eq]
  refine and_congr_right fun huv ↦ ?_
  rw [blockCondIndep_pair_empty_multivariateGaussian_iff m hS u v]
  have hsymm : S v u = S u v := by
    simpa using hS.isHermitian.apply u v
  simp [hsymm]

end GaussianProperties

section RestrictCoordsSection

/-- Coordinate restriction of `x : EuclideanSpace ℝ V` to a subset `W : Set V`. -/
def restrictCoords {V : Type*} (W : Set V) (x : EuclideanSpace ℝ V) : EuclideanSpace ℝ W :=
  WithLp.toLp 2 fun w : W ↦ x w.1

/-- Measurability of `restrictCoords W`. -/
@[fun_prop]
lemma measurable_restrictCoords {V : Type*} (W : Set V) : Measurable (restrictCoords W) := by
  unfold restrictCoords
  exact (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun w ↦ by fun_prop)

private lemma blockSigma_eq_comap_restrictCoords {V : Type*} {W A : Set V} (hAW : A ⊆ W) :
    blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) A =
      MeasurableSpace.comap (restrictCoords W)
        (blockSigma (fun w (y : EuclideanSpace ℝ W) ↦ y w) {w : W | w.1 ∈ A}) := by
  apply le_antisymm
  · refine (blockSigma_le_iff (S := A)).mpr fun v hv ↦ ?_
    have hfun : (fun x : EuclideanSpace ℝ V ↦ x v) =
        (fun y : EuclideanSpace ℝ W ↦ y ⟨v, hAW hv⟩) ∘ restrictCoords W := by
      funext x
      rfl
    rw [hfun]
    have hm : Measurable[blockSigma (fun w (y : EuclideanSpace ℝ W) ↦ y w) {w : W | w.1 ∈ A}]
        (fun y : EuclideanSpace ℝ W ↦ y ⟨v, hAW hv⟩) :=
      measurable_blockSigma_of_mem (Z := fun w (y : EuclideanSpace ℝ W) ↦ y w) hv
    exact hm.comp (comap_measurable _)
  · simp only [blockSigma_def, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun w hw ↦ le_iSup₂_of_le w.1 hw ?_
    rfl

/-- Invariance of `SubsigmaCondIndep` under pulling back sub-$\sigma$-algebras along a measurable
map `f : Ω → Ω'`. -/
theorem subsigmaCondIndep_comap_iff {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ' : MeasurableSpace Ω'] {f : Ω → Ω'} (hf : Measurable f)
    {m' m₁ m₂ : MeasurableSpace Ω'} (hm' : m' ≤ mΩ') (hm₁ : m₁ ≤ mΩ') (hm₂ : m₂ ≤ mΩ')
    {μ : Measure Ω} [IsFiniteMeasure μ] :
    SubsigmaCondIndep (m'.comap f) (m₁.comap f) (m₂.comap f) μ ↔
      SubsigmaCondIndep m' m₁ m₂ (@Measure.map Ω Ω' mΩ mΩ' f μ) := by
  let _ : MeasurableSpace Ω' := mΩ'
  have hmp : MeasurePreserving f μ (μ.map f) := ⟨hf, rfl⟩
  have hind_comp (s : Set Ω') :
      (s.indicator (fun _ ↦ (1 : ℝ))) ∘ f = (f ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := rfl
  have haes {s : Set Ω'} (hs : MeasurableSet[mΩ'] s) :
      AEStronglyMeasurable (s.indicator (fun _ ↦ (1 : ℝ))) (μ.map f) :=
    ((measurable_const (a := (1 : ℝ))).indicator hs).aestronglyMeasurable
  rw [subsigmaCondIndep_iff, subsigmaCondIndep_iff]
  constructor
  · intro h t₁ ht₁ t₂ ht₂
    have h0 := h ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
    have hc12 : μ[((f ⁻¹' t₁) ∩ (f ⁻¹' t₂)).indicator (fun _ ↦ (1 : ℝ)) | m'.comap f] =ᵐ[μ]
        (μ.map f)[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] ∘ f := by
      rw [← Set.preimage_inter, ← hind_comp]
      exact hmp.condExp_comap (m := m') hm' (haes ((hm₁ _ ht₁).inter (hm₂ _ ht₂)))
    have hc1 : μ[(f ⁻¹' t₁).indicator (fun _ ↦ (1 : ℝ)) | m'.comap f] =ᵐ[μ]
        (μ.map f)[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] ∘ f := by
      rw [← hind_comp]
      exact hmp.condExp_comap (m := m') hm' (haes (hm₁ _ ht₁))
    have hc2 : μ[(f ⁻¹' t₂).indicator (fun _ ↦ (1 : ℝ)) | m'.comap f] =ᵐ[μ]
        (μ.map f)[t₂.indicator (fun _ ↦ (1 : ℝ)) | m'] ∘ f := by
      rw [← hind_comp]
      exact hmp.condExp_comap (m := m') hm' (haes (hm₂ _ ht₂))
    have hae : ∀ᵐ x ∂μ,
        (μ.map f)[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] (f x) =
        ((μ.map f)[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] *
          (μ.map f)[t₂.indicator (fun _ ↦ (1 : ℝ)) | m']) (f x) := by
      filter_upwards [h0, hc12, hc1, hc2] with x hx h12 h1 h2
      rw [← Function.comp_apply (f := (μ.map f)[_ | m']) (g := f), ← h12, hx, Pi.mul_apply, h1, h2]
      rfl
    have hs12 : Measurable ((μ.map f)[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m']) :=
      stronglyMeasurable_condExp.measurable.mono hm' le_rfl
    have hs1 : Measurable ((μ.map f)[t₁.indicator (fun _ ↦ (1 : ℝ)) | m']) :=
      stronglyMeasurable_condExp.measurable.mono hm' le_rfl
    have hs2 : Measurable ((μ.map f)[t₂.indicator (fun _ ↦ (1 : ℝ)) | m']) :=
      stronglyMeasurable_condExp.measurable.mono hm' le_rfl
    exact (ae_map_iff hf.aemeasurable (measurableSet_eq_fun hs12 (hs1.mul hs2))).mpr hae
  · intro h s₁ hs₁ s₂ hs₂
    rcases hs₁ with ⟨t₁, ht₁, rfl⟩
    rcases hs₂ with ⟨t₂, ht₂, rfl⟩
    have h0 := ae_of_ae_map hf.aemeasurable (h ht₁ ht₂)
    have hc12 : μ[((f ⁻¹' t₁) ∩ (f ⁻¹' t₂)).indicator (fun _ ↦ (1 : ℝ)) | m'.comap f] =ᵐ[μ]
        (μ.map f)[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] ∘ f := by
      rw [← Set.preimage_inter, ← hind_comp]
      exact hmp.condExp_comap (m := m') hm' (haes ((hm₁ _ ht₁).inter (hm₂ _ ht₂)))
    have hc1 : μ[(f ⁻¹' t₁).indicator (fun _ ↦ (1 : ℝ)) | m'.comap f] =ᵐ[μ]
        (μ.map f)[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] ∘ f := by
      rw [← hind_comp]
      exact hmp.condExp_comap (m := m') hm' (haes (hm₁ _ ht₁))
    have hc2 : μ[(f ⁻¹' t₂).indicator (fun _ ↦ (1 : ℝ)) | m'.comap f] =ᵐ[μ]
        (μ.map f)[t₂.indicator (fun _ ↦ (1 : ℝ)) | m'] ∘ f := by
      rw [← hind_comp]
      exact hmp.condExp_comap (m := m') hm' (haes (hm₂ _ ht₂))
    filter_upwards [h0, hc12, hc1, hc2] with x hx h12 h1 h2
    rw [h12, Pi.mul_apply, h1, h2]
    exact hx

end RestrictCoordsSection

section GaussianMarginalization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pushing forward `multivariateGaussian m S` along `restrictCoords W` gives the marginal
multivariate Gaussian with submatrix covariance `S.submatrix Subtype.val Subtype.val`. -/
theorem map_restrictCoords_multivariateGaussian (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (W : Set V) [Fintype W] :
    (multivariateGaussian m S).map (restrictCoords W) =
      multivariateGaussian (restrictCoords W m) (S.submatrix Subtype.val Subtype.val) :=
  map_comp_multivariateGaussian m hS (Subtype.val : W → V)

/-- **Second unnumbered Remark (Section 4, `main.tex:538-539`, covariance graph of a marginal
subvector)**: the covariance graph of the subvector `X_W` equals the induced subgraph
`(supportGraph S).induce W`. -/
theorem covarianceGraph_restrictCoords_multivariateGaussian_eq (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (W : Set V) :
    covarianceGraph (fun w (y : EuclideanSpace ℝ W) ↦ y w)
        ((multivariateGaussian m S).map (restrictCoords W)) =
      (supportGraph S).induce W := by
  classical
  rw [map_restrictCoords_multivariateGaussian m hS W,
    covarianceGraph_multivariateGaussian_eq _ (hS.submatrix Subtype.val)]
  ext u v
  simp only [SimpleGraph.induce_adj, supportGraph_adj, Matrix.submatrix_apply, ne_eq]
  refine and_congr_left fun _ ↦ Subtype.ext_iff.ne

/-- Invariance of `blockCondIndep` under restricting coordinates to any superset `W ⊇ A ∪ B ∪ C`.
-/
theorem blockCondIndep_restrictCoords_iff (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) {A B C W : Set V} [Fintype W]
    (hAW : A ⊆ W) (hBW : B ⊆ W) (hCW : C ⊆ W) :
    blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S) A B C ↔
      blockCondIndep (fun w (y : EuclideanSpace ℝ W) ↦ y w)
        (multivariateGaussian (restrictCoords W m) (S.submatrix Subtype.val Subtype.val))
        {w : W | w.1 ∈ A} {w : W | w.1 ∈ B} {w : W | w.1 ∈ C} := by
  have hcoordW : ∀ w : W, Measurable (fun y : EuclideanSpace ℝ W ↦ y w) := fun _ ↦ by fun_prop
  have hres : Measurable (restrictCoords W) := measurable_restrictCoords W
  rw [blockCondIndep_iff, blockCondIndep_iff,
    ← map_restrictCoords_multivariateGaussian m hS W,
    blockSigma_eq_comap_restrictCoords hAW,
    blockSigma_eq_comap_restrictCoords hBW,
    blockSigma_eq_comap_restrictCoords hCW]
  exact subsigmaCondIndep_comap_iff hres
    (blockSigma_le (Z := fun w (y : EuclideanSpace ℝ W) ↦ y w) {w : W | w.1 ∈ C}
      (fun w _ ↦ hcoordW w))
    (blockSigma_le (Z := fun w (y : EuclideanSpace ℝ W) ↦ y w) {w : W | w.1 ∈ A}
      (fun w _ ↦ hcoordW w))
    (blockSigma_le (Z := fun w (y : EuclideanSpace ℝ W) ↦ y w) {w : W | w.1 ∈ B}
      (fun w _ ↦ hcoordW w))

/-- **Schur-complement precision characterization of pairwise conditional independence**: for
`S.PosDef`, `u ≠ v`, and `u, v ∉ C`, `X_u ⊥ X_v | X_C` under `multivariateGaussian m S` holds iff
the `(u, v)` entry of `(S_{W, W})⁻¹` vanishes, where `W = {u, v} ∪ C`. -/
theorem blockCondIndep_pair_multivariateGaussian_iff_submatrix_inv_eq_zero
    (m : EuclideanSpace ℝ V) {S : Matrix V V ℝ} (hS : S.PosDef)
    {C : Set V} {u v : V} (huv : u ≠ v) (huC : u ∉ C) (hvC : v ∉ C) :
    blockCondIndep (fun w (x : EuclideanSpace ℝ V) ↦ x w) (multivariateGaussian m S) {u} {v} C ↔
      let W : Set V := ({u, v} : Set V) ∪ C
      have : Fintype W := Fintype.ofFinite W
      (S.submatrix (fun w : W ↦ w.1) (fun w : W ↦ w.1))⁻¹
        ⟨u, Or.inl (Set.mem_insert u {v})⟩ ⟨v, Or.inl (Set.mem_insert_of_mem u rfl)⟩ = 0 := by
  dsimp only
  let W : Set V := ({u, v} : Set V) ∪ C
  have instFW : Fintype W := Fintype.ofFinite W
  let u' : W := ⟨u, Or.inl (Set.mem_insert u {v})⟩
  let v' : W := ⟨v, Or.inl (Set.mem_insert_of_mem u rfl)⟩
  have hAW : ({u} : Set V) ⊆ W := Set.singleton_subset_iff.mpr u'.2
  have hBW : ({v} : Set V) ⊆ W := Set.singleton_subset_iff.mpr v'.2
  have hCW : C ⊆ W := Set.subset_union_right
  rw [blockCondIndep_restrictCoords_iff m hS.posSemidef hAW hBW hCW]
  have hA' : {w : W | w.1 ∈ ({u} : Set V)} = {u'} := by
    ext w
    simp [u', Subtype.ext_iff]
  have hB' : {w : W | w.1 ∈ ({v} : Set V)} = {v'} := by
    ext w
    simp [v', Subtype.ext_iff]
  have hC' : {w : W | w.1 ∈ C} = Set.univ \ ({u', v'} : Set W) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    rcases w.2 with hwu | hwC
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwu
      rcases hwu with hwu | hwv
      · simp [u', Subtype.ext_iff, hwu, huC]
      · simp [v', Subtype.ext_iff, hwv, hvC]
    · refine ⟨fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun _ ↦ hwC⟩
      · have hw : w.1 = u := congrArg Subtype.val h
        exact huC (hw ▸ hwC)
      · have hw : w.1 = v := congrArg Subtype.val h
        exact hvC (hw ▸ hwC)
  have huv' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
  let S_W : Matrix W W ℝ := S.submatrix (fun w : W ↦ w.1) (fun w : W ↦ w.1)
  have hSW : S_W.PosDef := hS.submatrix Subtype.val_injective
  rw [hA', hB', hC', Subsingleton.elim (Fintype.ofFinite W) instFW]
  exact blockCondIndep_multivariateGaussian_pair_iff_prec_eq_zero _ hSW huv'

end GaussianMarginalization

/-! ### 4. Block Conditional Independence Equivalence (Eqs. (13) and (15)) -/

section BlockFactorization

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma condDistrib_gaussian_block_map
    {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {m' : EuclideanSpace ℝ (α ⊕ β)} {S' : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (hS' : S'.PosSemidef) {μ : Measure (EuclideanSpace ℝ V)} [IsProbabilityMeasure μ]
    {Φ : EuclideanSpace ℝ V → EuclideanSpace ℝ (α ⊕ β)}
    (hΦ_law : HasLaw Φ (multivariateGaussian m' S') μ)
    {k : EuclideanSpace ℝ V → EuclideanSpace ℝ β} (hk : Measurable k)
    (hk_eq : k = fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).2)
    (φ : EuclideanSpace ℝ α → γ) (h : EuclideanSpace ℝ V → γ) (hφ : Measurable φ)
    (heq : φ ∘ (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).1) = h) :
    condDistrib h k μ =ᵐ[μ.map k] (m'.gaussianCondKernel S').map φ := by
  subst hk_eq
  have hcd_block : condDistrib (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).1)
      (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).2) μ =ᵐ[μ.map
        (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).2)]
      m'.gaussianCondKernel S' :=
    condDistrib_multivariateGaussian Φ m' hΦ_law hS'
  have hcomp := condDistrib_comp (μ := μ) hk.aemeasurable
    (by fun_prop : AEMeasurable (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).1) μ) hφ
  rw [heq] at hcomp
  filter_upwards [hcomp, hcd_block] with z hz1 hz2
  rw [hz1, Kernel.map_apply _ hφ, Kernel.map_apply _ hφ, hz2]

private def partitionEquiv {A B C W : Set V} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hW : W = A ∪ B ∪ C) : (A ⊕ B) ⊕ C ≃ W where
  toFun
    | Sum.inl (Sum.inl a) => ⟨a.1, hW ▸ Or.inl (Or.inl a.2)⟩
    | Sum.inl (Sum.inr b) => ⟨b.1, hW ▸ Or.inl (Or.inr b.2)⟩
    | Sum.inr c => ⟨c.1, hW ▸ Or.inr c.2⟩
  invFun w :=
    if hwA : w.1 ∈ A then Sum.inl (Sum.inl ⟨w.1, hwA⟩)
    else if hwB : w.1 ∈ B then Sum.inl (Sum.inr ⟨w.1, hwB⟩)
    else Sum.inr ⟨w.1, by
      have hw : w.1 ∈ A ∪ B ∪ C := hW ▸ w.2
      rcases hw with (h | h) | h
      · exact (hwA h).elim
      · exact (hwB h).elim
      · exact h⟩
  left_inv
    | Sum.inl (Sum.inl a) => by simp [a.2]
    | Sum.inl (Sum.inr b) => by
      have hbA : b.1 ∉ A := fun h ↦ Set.disjoint_left.mp hAB h b.2
      simp [hbA, b.2]
    | Sum.inr c => by
      have hcA : c.1 ∉ A := fun h ↦ Set.disjoint_left.mp hAC h c.2
      have hcB : c.1 ∉ B := fun h ↦ Set.disjoint_left.mp hBC h c.2
      simp [hcA, hcB]
  right_inv w := by
    by_cases hwA : w.1 ∈ A
    · simp [hwA]
    · by_cases hwB : w.1 ∈ B
      · simp [hwA, hwB]
      · simp [hwA, hwB]

/-- **Eqs. (13) and (15)**: for a nondegenerate
multivariate Gaussian `multivariateGaussian m S` (`S.PosDef`) and pairwise disjoint
`(A, B, C)`, block conditional independence `X_A ⊥ X_B | X_C` holds if and only if
`X_u ⊥ X_v | X_C` holds for every pair `(u, v) ∈ A × B`. -/
theorem blockCondIndep_multivariateGaussian_iff_forall_pair (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosDef) {A B C : Set V} (hdisj : IsPairwiseDisjoint A B C) :
    blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S) A B C ↔
      ∀ u ∈ A, ∀ v ∈ B,
        blockCondIndep (fun w (x : EuclideanSpace ℝ V) ↦ x w)
          (multivariateGaussian m S) {u} {v} C := by
  classical
  have hcoord : ∀ v : V, Measurable (fun x : EuclideanSpace ℝ V ↦ x v) := fun _ ↦ by fun_prop
  constructor
  · intro hCI u hu v hv
    exact (isSemiGraphoid_blockCondIndep hcoord).mono
      (Set.singleton_subset_iff.mpr hu) (Set.singleton_subset_iff.mpr hv) hCI
  · intro hpair
    let W : Set V := A ∪ B ∪ C
    let e : (A ⊕ B) ⊕ C ≃ W := partitionEquiv hdisj.1 hdisj.2.1 hdisj.2.2 rfl
    let f_idx : (A ⊕ B) ⊕ C → V := fun z ↦ (e z).1
    have hf_inj : Function.Injective f_idx := Subtype.val_injective.comp e.injective
    let m' : EuclideanSpace ℝ ((A ⊕ B) ⊕ C) := WithLp.toLp 2 fun z ↦ m (f_idx z)
    let S' : Matrix ((A ⊕ B) ⊕ C) ((A ⊕ B) ⊕ C) ℝ := S.submatrix f_idx f_idx
    have hS' : S'.PosDef := hS.submatrix hf_inj
    let μ := multivariateGaussian m S
    let Φ : EuclideanSpace ℝ V → EuclideanSpace ℝ ((A ⊕ B) ⊕ C) :=
      fun x ↦ WithLp.toLp 2 fun z ↦ x (f_idx z)
    have hΦ_meas : Measurable Φ :=
      (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun z ↦ by fun_prop)
    have hΦ_law : HasLaw Φ (multivariateGaussian m' S') μ :=
      ⟨hΦ_meas.aemeasurable, map_comp_multivariateGaussian m hS.posSemidef f_idx⟩
    let k : EuclideanSpace ℝ V → EuclideanSpace ℝ C :=
      fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).2
    let f : EuclideanSpace ℝ V → EuclideanSpace ℝ A :=
      fun x ↦ (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (Φ x)).1).1
    let g : EuclideanSpace ℝ V → EuclideanSpace ℝ B :=
      fun x ↦ (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (Φ x)).1).2
    have hf : Measurable f := by fun_prop
    have hg : Measurable g := by fun_prop
    have hk : Measurable k := by fun_prop
    have hsA : blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) A =
        MeasurableSpace.comap f inferInstance := by
      apply le_antisymm
      · refine blockSigma_le_iff.mpr fun u hu ↦ ?_
        have hfun : (fun x : EuclideanSpace ℝ V ↦ x u) =
            (fun y : EuclideanSpace ℝ A ↦ y ⟨u, hu⟩) ∘ f := by
          funext x
          rfl
        rw [hfun]
        exact (by fun_prop : Measurable fun y : EuclideanSpace ℝ A ↦ y ⟨u, hu⟩).comp
          (comap_measurable _)
      · refine Measurable.comap_le ?_
        refine (MeasurableEquiv.toLp 2 _).measurable.comp ?_
        let _ : MeasurableSpace (EuclideanSpace ℝ V) :=
          blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) A
        refine Measurable.of_eval fun a ↦ ?_
        exact measurable_blockSigma_of_mem (Z := fun v (x : EuclideanSpace ℝ V) ↦ x v) a.2
    have hsB : blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) B =
        MeasurableSpace.comap g inferInstance := by
      apply le_antisymm
      · refine blockSigma_le_iff.mpr fun v hv ↦ ?_
        have hfun : (fun x : EuclideanSpace ℝ V ↦ x v) =
            (fun y : EuclideanSpace ℝ B ↦ y ⟨v, hv⟩) ∘ g := by
          funext x
          rfl
        rw [hfun]
        exact (by fun_prop : Measurable fun y : EuclideanSpace ℝ B ↦ y ⟨v, hv⟩).comp
          (comap_measurable _)
      · refine Measurable.comap_le ?_
        refine (MeasurableEquiv.toLp 2 _).measurable.comp ?_
        let _ : MeasurableSpace (EuclideanSpace ℝ V) :=
          blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) B
        refine Measurable.of_eval fun b ↦ ?_
        exact measurable_blockSigma_of_mem (Z := fun v (x : EuclideanSpace ℝ V) ↦ x v) b.2
    have hsC : blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) C =
        MeasurableSpace.comap k inferInstance := by
      apply le_antisymm
      · refine blockSigma_le_iff.mpr fun c hc ↦ ?_
        have hfun : (fun x : EuclideanSpace ℝ V ↦ x c) =
            (fun y : EuclideanSpace ℝ C ↦ y ⟨c, hc⟩) ∘ k := by
          funext x
          rfl
        rw [hfun]
        exact (by fun_prop : Measurable fun y : EuclideanSpace ℝ C ↦ y ⟨c, hc⟩).comp
          (comap_measurable _)
      · refine Measurable.comap_le ?_
        refine (MeasurableEquiv.toLp 2 _).measurable.comp ?_
        let _ : MeasurableSpace (EuclideanSpace ℝ V) :=
          blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) C
        refine Measurable.of_eval fun c ↦ ?_
        exact measurable_blockSigma_of_mem (Z := fun v (x : EuclideanSpace ℝ V) ↦ x v) c.2
    rw [blockCondIndep_iff_condIndep hcoord]
    simp only [hsA, hsB, hsC]
    rw [← condIndepFun_iff_condIndep]
    let toProdAB : EuclideanSpace ℝ (A ⊕ B) → EuclideanSpace ℝ A × EuclideanSpace ℝ B :=
      EuclideanSpace.sumEquivProd
    have htoProdAB : Measurable toProdAB := by fun_prop
    have hcd_fg : condDistrib (fun x ↦ (f x, g x)) k μ =ᵐ[μ.map k]
        (m'.gaussianCondKernel S').map toProdAB :=
      condDistrib_gaussian_block_map hS'.posSemidef hΦ_law hk rfl
        toProdAB (fun x ↦ (f x, g x)) htoProdAB (by funext x; rfl)
    have hcd_f : condDistrib f k μ =ᵐ[μ.map k]
        (m'.gaussianCondKernel S').map (fun y ↦ (EuclideanSpace.sumEquivProd y).1) :=
      condDistrib_gaussian_block_map hS'.posSemidef hΦ_law hk rfl
        (fun y ↦ (EuclideanSpace.sumEquivProd y).1) f (by fun_prop) (by funext x; rfl)
    have hcd_g : condDistrib g k μ =ᵐ[μ.map k]
        (m'.gaussianCondKernel S').map (fun y ↦ (EuclideanSpace.sumEquivProd y).2) :=
      condDistrib_gaussian_block_map hS'.posSemidef hΦ_law hk rfl
        (fun y ↦ (EuclideanSpace.sumEquivProd y).2) g (by fun_prop) (by funext x; rfl)
    have hci_iff : CondIndepFun (MeasurableSpace.comap k inferInstance) hk.comap_le f g μ ↔
        condDistrib (fun x ↦ (f x, g x)) k μ =ᵐ[μ.map k]
          (condDistrib f k μ ×ₖ condDistrib g k μ) := by
      rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hf hg hk,
        ← Measure.compProd_eq_comp_prod,
        ← compProd_map_condDistrib hk.aemeasurable (hf.prodMk hg).aemeasurable,
        Kernel.compProd_eq_iff]
    have _ : IsProbabilityMeasure (μ.map k) :=
      (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).mpr inferInstance
    have hcross : (S'.gaussianCondCov).submatrix Sum.inl Sum.inr = 0 := by
      ext a b
      have hpab := hpair a.1 a.2 b.1 b.2
      have hsa : blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) {a.1} =
          MeasurableSpace.comap (fun x : EuclideanSpace ℝ V ↦ x a.1) inferInstance := by
        simp [blockSigma_def]
      have hsb : blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) {b.1} =
          MeasurableSpace.comap (fun x : EuclideanSpace ℝ V ↦ x b.1) inferInstance := by
        simp [blockSigma_def]
      rw [blockCondIndep_iff_condIndep hcoord] at hpab
      simp only [hsa, hsb, hsC] at hpab
      rw [← condIndepFun_iff_condIndep] at hpab
      have hcd_ab : condDistrib (fun x : EuclideanSpace ℝ V ↦ (x a.1, x b.1)) k μ =ᵐ[μ.map k]
          (m'.gaussianCondKernel S').map
            (fun y : EuclideanSpace ℝ (A ⊕ B) ↦ (y (Sum.inl a), y (Sum.inr b))) :=
        condDistrib_gaussian_block_map hS'.posSemidef hΦ_law hk rfl
          (fun y : EuclideanSpace ℝ (A ⊕ B) ↦ (y (Sum.inl a), y (Sum.inr b)))
          (fun x : EuclideanSpace ℝ V ↦ (x a.1, x b.1))
          ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (A ⊕ B) ↦ y (Sum.inl a)).prodMk
            (by fun_prop : Measurable fun y : EuclideanSpace ℝ (A ⊕ B) ↦ y (Sum.inr b)))
          (by funext x; rfl)
      have hcd_a : condDistrib (fun x : EuclideanSpace ℝ V ↦ x a.1) k μ =ᵐ[μ.map k]
          (m'.gaussianCondKernel S').map
            (fun y : EuclideanSpace ℝ (A ⊕ B) ↦ y (Sum.inl a)) :=
        condDistrib_gaussian_block_map hS'.posSemidef hΦ_law hk rfl
          (fun y : EuclideanSpace ℝ (A ⊕ B) ↦ y (Sum.inl a))
          (fun x : EuclideanSpace ℝ V ↦ x a.1) (by fun_prop) (by funext x; rfl)
      have hcd_b : condDistrib (fun x : EuclideanSpace ℝ V ↦ x b.1) k μ =ᵐ[μ.map k]
          (m'.gaussianCondKernel S').map
            (fun y : EuclideanSpace ℝ (A ⊕ B) ↦ y (Sum.inr b)) :=
        condDistrib_gaussian_block_map hS'.posSemidef hΦ_law hk rfl
          (fun y : EuclideanSpace ℝ (A ⊕ B) ↦ y (Sum.inr b))
          (fun x : EuclideanSpace ℝ V ↦ x b.1) (by fun_prop) (by funext x; rfl)
      have hpab_ae : condDistrib (fun x ↦ (x a.1, x b.1)) k μ =ᵐ[μ.map k]
          (condDistrib (fun x : EuclideanSpace ℝ V ↦ x a.1) k μ ×ₖ
            condDistrib (fun x : EuclideanSpace ℝ V ↦ x b.1) k μ) := by
        rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
          (by fun_prop) (by fun_prop) hk,
          ← Measure.compProd_eq_comp_prod,
          ← compProd_map_condDistrib hk.aemeasurable ((by fun_prop : Measurable fun x :
            EuclideanSpace ℝ V ↦ x a.1).prodMk (by fun_prop)).aemeasurable,
          Kernel.compProd_eq_iff] at hpab
        exact hpab
      have hall : ∀ᵐ z ∂(μ.map k),
          (m'.gaussianCondKernel S' z).map
            (fun y : EuclideanSpace ℝ (A ⊕ B) ↦ (y (Sum.inl a), y (Sum.inr b))) =
          ((m'.gaussianCondKernel S' z).map
            (fun y : EuclideanSpace ℝ (A ⊕ B) ↦ y (Sum.inl a))).prod
          ((m'.gaussianCondKernel S' z).map
            (fun y : EuclideanSpace ℝ (A ⊕ B) ↦ y (Sum.inr b))) := by
        filter_upwards [hpab_ae, hcd_ab, hcd_a, hcd_b] with z hz hzab hza hzb
        rw [← Kernel.map_apply _ (by fun_prop), ← hzab, hz, Kernel.prod_apply, hza, hzb,
          Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop)]
      obtain ⟨z, hz⟩ := hall.exists
      rw [EuclideanSpace.gaussianCondKernel_apply] at hz
      have hind := (indepFun_iff_map_prod_eq_prod_map_map
        (μ := multivariateGaussian (m'.gaussianCondMean S' z) S'.gaussianCondCov)
        (f := fun y : EuclideanSpace ℝ (A ⊕ B) ↦ y (Sum.inl a))
        (g := fun y : EuclideanSpace ℝ (A ⊕ B) ↦ y (Sum.inr b))
        (by fun_prop) (by fun_prop)).mpr hz
      exact (indepFun_eval_multivariateGaussian_iff_cov_eq_zero _
        hS'.posSemidef.gaussianCondCov (Sum.inl a) (Sum.inr b)).mp hind
    rw [hci_iff]
    filter_upwards [hcd_fg, hcd_f, hcd_g] with z hzfg hzf hzg
    rw [hzfg, Kernel.prod_apply, hzf, hzg, Kernel.map_apply _ htoProdAB,
      Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop),
      EuclideanSpace.gaussianCondKernel_apply]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (μ := multivariateGaussian (m'.gaussianCondMean S' z) S'.gaussianCondCov)
      (f := fun y : EuclideanSpace ℝ (A ⊕ B) ↦ (EuclideanSpace.sumEquivProd y).1)
      (g := fun y : EuclideanSpace ℝ (A ⊕ B) ↦ (EuclideanSpace.sumEquivProd y).2)
      (by fun_prop) (by fun_prop)).mp
      ((indepFun_sumEquivProd_multivariateGaussian_iff _ hS'.posSemidef.gaussianCondCov).mpr hcross)

end BlockFactorization

/-! ### 5. Covariance Intersection and Covariance Global Markov for Multivariate Gaussians -/

section GaussianCovarianceMarkov

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Eq. (5)**: every multivariate Gaussian distribution `multivariateGaussian m S`
(`S.PosSemidef`) satisfies the covariance intersection property. -/
theorem satisfiesCovarianceIntersection_multivariateGaussian (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) :
    SatisfiesCovarianceIntersection
      (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S) := by
  classical
  intro A B C _ hAB hAC
  let idx : B ⊕ (C ⊕ A) → V
    | Sum.inl b => b.1
    | Sum.inr (Sum.inl c) => c.1
    | Sum.inr (Sum.inr a) => a.1
  let m' : EuclideanSpace ℝ (B ⊕ (C ⊕ A)) := WithLp.toLp 2 fun z ↦ m (idx z)
  let S' : Matrix (B ⊕ (C ⊕ A)) (B ⊕ (C ⊕ A)) ℝ := S.submatrix idx idx
  have hS' : S'.PosSemidef := hS.submatrix idx
  let Φ : EuclideanSpace ℝ V → EuclideanSpace ℝ (B ⊕ (C ⊕ A)) :=
    fun x ↦ WithLp.toLp 2 fun z ↦ x (idx z)
  have hΦ_law : HasLaw Φ (multivariateGaussian m' S') (multivariateGaussian m S) :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ by fun_prop)
      |>.aemeasurable, map_comp_multivariateGaussian m hS idx⟩
  have hcoord : ∀ v : V, Measurable (fun x : EuclideanSpace ℝ V ↦ x v) := fun _ ↦ by fun_prop
  have hsA : blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) A =
      MeasurableSpace.comap
        (fun x : EuclideanSpace ℝ V ↦
          (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (Φ x)).2).2)
        inferInstance := by
    apply le_antisymm
    · refine blockSigma_le_iff.mpr fun a ha ↦ ?_
      have hfun : (fun x : EuclideanSpace ℝ V ↦ x a) =
          (fun y : EuclideanSpace ℝ A ↦ y ⟨a, ha⟩) ∘
            fun x ↦ (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (Φ x)).2).2 := by
        funext x
        rfl
      rw [hfun]
      exact (by fun_prop : Measurable fun y : EuclideanSpace ℝ A ↦ y ⟨a, ha⟩).comp
        (comap_measurable _)
    · refine Measurable.comap_le ?_
      refine (MeasurableEquiv.toLp 2 _).measurable.comp ?_
      let _ : MeasurableSpace (EuclideanSpace ℝ V) :=
        blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) A
      refine Measurable.of_eval fun a ↦ ?_
      exact measurable_blockSigma_of_mem (Z := fun v (x : EuclideanSpace ℝ V) ↦ x v) a.2
  have hsBC : blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) (B ∪ C) =
      MeasurableSpace.comap
        (fun x : EuclideanSpace ℝ V ↦
          ((EuclideanSpace.sumEquivProd (Φ x)).1,
            (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (Φ x)).2).1))
        inferInstance := by
    apply le_antisymm
    · refine blockSigma_le_iff.mpr fun w hw ↦ ?_
      rcases hw with hwB | hwC
      · have hfun : (fun x : EuclideanSpace ℝ V ↦ x w) =
            (fun p : EuclideanSpace ℝ B × EuclideanSpace ℝ C ↦ p.1 ⟨w, hwB⟩) ∘
              fun x ↦ ((EuclideanSpace.sumEquivProd (Φ x)).1,
                (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (Φ x)).2).1) := by
          funext x
          rfl
        rw [hfun]
        exact (by fun_prop : Measurable fun p : EuclideanSpace ℝ B × EuclideanSpace ℝ C ↦
          p.1 ⟨w, hwB⟩).comp (comap_measurable _)
      · have hfun : (fun x : EuclideanSpace ℝ V ↦ x w) =
            (fun p : EuclideanSpace ℝ B × EuclideanSpace ℝ C ↦ p.2 ⟨w, hwC⟩) ∘
              fun x ↦ ((EuclideanSpace.sumEquivProd (Φ x)).1,
                (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (Φ x)).2).1) := by
          funext x
          rfl
        rw [hfun]
        exact (by fun_prop : Measurable fun p : EuclideanSpace ℝ B × EuclideanSpace ℝ C ↦
          p.2 ⟨w, hwC⟩).comp (comap_measurable _)
    · refine Measurable.comap_le ?_
      refine Measurable.prodMk ?_ ?_
      · refine (MeasurableEquiv.toLp 2 _).measurable.comp ?_
        let _ : MeasurableSpace (EuclideanSpace ℝ V) :=
          blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) (B ∪ C)
        refine Measurable.of_eval fun b ↦ ?_
        exact measurable_blockSigma_of_mem (Z := fun v (x : EuclideanSpace ℝ V) ↦ x v) (Or.inl b.2)
      · refine (MeasurableEquiv.toLp 2 _).measurable.comp ?_
        let _ : MeasurableSpace (EuclideanSpace ℝ V) :=
          blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) (B ∪ C)
        refine Measurable.of_eval fun c ↦ ?_
        exact measurable_blockSigma_of_mem (Z := fun v (x : EuclideanSpace ℝ V) ↦ x v) (Or.inr c.2)
  have hemp : blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) (∅ : Set V) = ⊥ := by
    simp [blockSigma_def]
  have hzero_BA : ∀ (b : B) (a : A), S b.1 a.1 = 0 := fun b a ↦ by
    have hba := (isSemiGraphoid_blockCondIndep hcoord).mono
      (Set.singleton_subset_iff.mpr a.2) (Set.singleton_subset_iff.mpr b.2) hAB
    rw [blockCondIndep_pair_empty_multivariateGaussian_iff m hS a.1 b.1] at hba
    have hsymm : S b.1 a.1 = S a.1 b.1 := by simpa using hS.isHermitian.apply a.1 b.1
    rw [hsymm, hba]
  have hzero_CA : ∀ (c : C) (a : A), S c.1 a.1 = 0 := fun c a ↦ by
    have hca := (isSemiGraphoid_blockCondIndep hcoord).mono
      (Set.singleton_subset_iff.mpr a.2) (Set.singleton_subset_iff.mpr c.2) hAC
    rw [blockCondIndep_pair_empty_multivariateGaussian_iff m hS a.1 c.1] at hca
    have hsymm : S c.1 a.1 = S a.1 c.1 := by simpa using hS.isHermitian.apply a.1 c.1
    rw [hsymm, hca]
  let L : Matrix (B ⊕ C) (B ⊕ (C ⊕ A)) ℝ :=
    Matrix.of fun bc z ↦
      match bc, z with
      | Sum.inl b, Sum.inl b' => if b = b' then 1 else 0
      | Sum.inr c, Sum.inr (Sum.inl c') => if c = c' then 1 else 0
      | _, _ => 0
  let R : Matrix A (B ⊕ (C ⊕ A)) ℝ :=
    Matrix.of fun a z ↦
      match z with
      | Sum.inr (Sum.inr a') => if a = a' then 1 else 0
      | _ => 0
  have hcross : L * S' * R.transpose = 0 := by
    ext (b | c) a <;>
      simp [L, R, S', idx, Matrix.mul_apply, Fintype.sum_sum_type, hzero_BA, hzero_CA]
  have hind_mat := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS' hΦ_law L R).mpr hcross
  rw [blockCondIndep_iff]
  simp only [hsA, hsBC, hemp]
  refine (subsigmaCondIndep_bot_iff
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ V ↦
        (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (Φ x)).2).2).comap_le
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ V ↦
        ((EuclideanSpace.sumEquivProd (Φ x)).1,
          (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (Φ x)).2).1)).comap_le
      (multivariateGaussian m S)).mpr ?_
  let mapL : EuclideanSpace ℝ (B ⊕ C) → EuclideanSpace ℝ B × EuclideanSpace ℝ C :=
    EuclideanSpace.sumEquivProd
  have hmapL : Measurable mapL := by fun_prop
  have hL_eq : (fun x : EuclideanSpace ℝ V ↦
      ((EuclideanSpace.sumEquivProd (Φ x)).1,
        (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (Φ x)).2).1)) =
      mapL ∘ (fun x ↦ L.toEuclideanLin (Φ x)) := by
    funext x
    ext i <;> simp [mapL, L, Matrix.mulVec, dotProduct]
  have hR_eq : (fun x : EuclideanSpace ℝ V ↦
      (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (Φ x)).2).2) =
      fun x ↦ R.toEuclideanLin (Φ x) := by
    funext x
    ext a
    simp [R, Matrix.mulVec, dotProduct]
  rw [hL_eq, hR_eq]
  clear_value L R
  exact (hind_mat.symm).comp measurable_id hmapL

private lemma submatrix_inv_apply_eq_zero_of_no_walk {V : Type*}
    {S : Matrix V V ℝ} (hS : S.PosDef) (W : Set V) [Fintype W] [DecidableEq W] (u' v' : W)
    (hno : ∀ _p : (supportGraph (S.submatrix (fun w : W ↦ w.1) (fun w : W ↦ w.1))).Walk u' v',
      False) :
    (S.submatrix (fun w : W ↦ w.1) (fun w : W ↦ w.1))⁻¹ u' v' = 0 := by
  have hS_W : (S.submatrix (fun w : W ↦ w.1) (fun w : W ↦ w.1)).PosDef :=
    hS.submatrix Subtype.val_injective
  rw [inv_apply_eq_sum_path hS_W.isHermitian.isSymm u' v']
  have hemp :
      pathFinset (supportGraph (S.submatrix (fun w : W ↦ w.1) (fun w : W ↦ w.1))) u' v' = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p _
    exact hno p.1
  simp only [hemp, Finset.sum_empty]

/-- **Dual covariance global Markov property (Proposition 2(ii))**: for any
nondegenerate multivariate Gaussian `multivariateGaussian m S` (`S.PosDef`),
`IsCovarianceGlobalMarkovAlt` holds with respect to `supportGraph S`. -/
theorem isCovarianceGlobalMarkovAlt_multivariateGaussian (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosDef) :
    IsCovarianceGlobalMarkovAlt
      (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S) (supportGraph S) := by
  intro A B S_sep hdisj hsep
  obtain ⟨C, hC_def⟩ : ∃ C : Set V, C = Set.univ \ (A ∪ B ∪ S_sep) := ⟨_, rfl⟩
  have hdisjC : IsPairwiseDisjoint A B C := hC_def ▸ hdisj.compl_union
  rw [← hC_def, blockCondIndep_multivariateGaussian_iff_forall_pair m hS hdisjC]
  intro u huA v hvB
  have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp hdisj.1 huA (h ▸ hvB)
  have huC : u ∉ C := fun h ↦ Set.disjoint_left.mp hdisjC.2.1 huA h
  have hvC : v ∉ C := fun h ↦ Set.disjoint_left.mp hdisjC.2.2 hvB h
  rw [blockCondIndep_pair_multivariateGaussian_iff_submatrix_inv_eq_zero m hS huv huC hvC]
  dsimp only
  let W : Set V := ({u, v} : Set V) ∪ C
  have instFW : Fintype W := Fintype.ofFinite W
  let u' : W := ⟨u, Or.inl (Set.mem_insert u {v})⟩
  let v' : W := ⟨v, Or.inl (Set.mem_insert_of_mem u rfl)⟩
  rw [Subsingleton.elim (Fintype.ofFinite W) instFW]
  refine submatrix_inv_apply_eq_zero_of_no_walk hS W u' v' fun p ↦ ?_
  let w : (supportGraph S).Walk u v :=
    p.map
      { toFun := Subtype.val
        map_rel' := fun hadj ↦ by
          simpa only [supportGraph_adj, Matrix.submatrix_apply, ne_eq, Subtype.coe_inj] using hadj }
  obtain ⟨z, hz_supp, hzS⟩ := hsep huA hvB w
  simp only [w, SimpleGraph.Walk.support_map, List.mem_map] at hz_supp
  obtain ⟨q, hq_supp, rfl⟩ := hz_supp
  have hxS : q.1 ∈ S_sep := hzS
  have hxW : q.1 ∈ ({u, v} : Set V) ∪ C := q.2
  generalize hx_eq : q.1 = x at hxS hxW
  clear hq_supp hzS q hx_eq
  rcases hxW with hq | hqC
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact Set.disjoint_left.mp hdisj.2.1 huA hxS
    · exact Set.disjoint_left.mp hdisj.2.2 hvB hxS
  · rw [hC_def] at hqC
    exact hqC.2 (Or.inr hxS)

/-- **Eq. (6)**: every nondegenerate multivariate Gaussian distribution
`multivariateGaussian m S` (`S.PosDef`) satisfies the covariance global Markov property with
respect to `supportGraph S`. -/
theorem isCovarianceGlobalMarkov_multivariateGaussian (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosDef) :
    IsCovarianceGlobalMarkov
      (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S) (supportGraph S) :=
  (isCovarianceGlobalMarkov_iff_alt _ _ _).mpr
    (isCovarianceGlobalMarkovAlt_multivariateGaussian m hS)

end GaussianCovarianceMarkov

end Papers.arxiv_0912_2407
