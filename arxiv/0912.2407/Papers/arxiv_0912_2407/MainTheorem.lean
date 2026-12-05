module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhafer Malouche, Bala Rajaratnam, "Gaussian
   Covariance faithful Markov Trees", arXiv:0912.2407v1, https://arxiv.org/abs/0912.2407. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0912_2407.GraphPrelims
public import Papers.arxiv_0912_2407.PathInverse
public import Papers.arxiv_0912_2407.GaussianMarkov

/-!
# Covariance Faithfulness of Gaussian Markov Trees and Concrete Witnesses

Formalizes the main theorem (Theorem 3, Section 4), the 8-vertex covariance tree example
(Example 1, Figures 1 and 2), the concentration-graph induced-subgraph counterexample (second
unnumbered Remark, Section 4, `main.tex:538-539`), and compiling counterexamples for the sign
discrepancies documented in `Papers/arxiv_0912_2407/README.md` (`## Formalization Notes`) for
Dhafer Malouche and Bala Rajaratnam, *"Gaussian Covariance faithful Markov Trees"*
(`arXiv:0912.2407v1`, December 14, 2009).

## Main declarations

- `Papers.arxiv_0912_2407.blockCondIndep_of_hasLaw_iff` and
  `Papers.arxiv_0912_2407.isCovarianceFaithful_of_hasLaw_iff`: transfer of block conditional
  independence and covariance faithfulness between a random vector `X` and its law `P.map X`.
- `Papers.arxiv_0912_2407.isCovarianceFaithfulAlt_multivariateGaussian_of_isAcyclic`,
  `Papers.arxiv_0912_2407.isCovarianceFaithful_multivariateGaussian_of_isAcyclic`,
  `Papers.arxiv_0912_2407.isCovarianceFaithful_multivariateGaussian_of_isTree`
  (Theorem 3), and their random-vector forms
  `Papers.arxiv_0912_2407.isCovarianceFaithful_of_hasLaw_multivariateGaussian_of_isAcyclic` and
  `Papers.arxiv_0912_2407.isCovarianceFaithful_of_hasLaw_multivariateGaussian_of_isTree`.
- `Papers.arxiv_0912_2407.exampleEightTree`, `Papers.arxiv_0912_2407.exampleEightTree_isTree`,
  `Papers.arxiv_0912_2407.exampleEightCov`, `Papers.arxiv_0912_2407.exampleEightCov_posDef`,
  `Papers.arxiv_0912_2407.exampleEight_not_separates`, and
  `Papers.arxiv_0912_2407.exampleEight_not_blockCondIndep` (Example 1, Figures 1 and 2).
- `Papers.arxiv_0912_2407.remarkOnePrecision`, `Papers.arxiv_0912_2407.remarkOneCov`, and
  `Papers.arxiv_0912_2407.remarkOne_concentration_induced_ne` (second unnumbered Remark,
  Section 4, `main.tex:538-539`).
- `Papers.arxiv_0912_2407.errata_kgraphs_sign_counterexample` and
  `Papers.arxiv_0912_2407.errata_even_cycle_sign_counterexample`
  (see `Papers/arxiv_0912_2407/README.md` `## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_0912_2407

/-! ### 1. Law-Transfer Bridge for Block Conditional Independence and Faithfulness -/

section LawTransfer

variable {V Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma blockSigma_comp_eq_comap (X : Ω → EuclideanSpace ℝ V) (A : Set V) :
    blockSigma (fun v ω ↦ X ω v) A =
      MeasurableSpace.comap X (blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) A) := by
  simp only [blockSigma_def, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

/-- Block conditional independence for a measurable random vector `X : Ω → EuclideanSpace ℝ V`
under `P` is equivalent to block conditional independence for the coordinate projections under the
pushforward law `P.map X`. -/
theorem blockCondIndep_of_hasLaw_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ V} {μ : Measure (EuclideanSpace ℝ V)}
    (hX_meas : Measurable X) (hX : HasLaw X μ P) (A B C : Set V) :
    blockCondIndep (fun v ω ↦ X ω v) P A B C ↔
      blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v) μ A B C := by
  have hcoord : ∀ v : V, Measurable (fun x : EuclideanSpace ℝ V ↦ x v) := fun _ ↦ by fun_prop
  rw [blockCondIndep_iff, blockCondIndep_iff,
    blockSigma_comp_eq_comap X A, blockSigma_comp_eq_comap X B, blockSigma_comp_eq_comap X C,
    ← hX.map_eq]
  exact subsigmaCondIndep_comap_iff hX_meas
    (blockSigma_le (Z := fun v (x : EuclideanSpace ℝ V) ↦ x v) C (fun v _ ↦ hcoord v))
    (blockSigma_le (Z := fun v (x : EuclideanSpace ℝ V) ↦ x v) A (fun v _ ↦ hcoord v))
    (blockSigma_le (Z := fun v (x : EuclideanSpace ℝ V) ↦ x v) B (fun v _ ↦ hcoord v))

/-- Covariance faithfulness of a random vector `X` under `P` is equivalent to covariance
faithfulness of its law `P.map X`. -/
theorem isCovarianceFaithful_of_hasLaw_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ V} {μ : Measure (EuclideanSpace ℝ V)}
    (hX_meas : Measurable X) (hX : HasLaw X μ P) (G₀ : SimpleGraph V) :
    IsCovarianceFaithful (fun v ω ↦ X ω v) P G₀ ↔
      IsCovarianceFaithful (fun v (x : EuclideanSpace ℝ V) ↦ x v) μ G₀ := by
  refine forall₃_congr fun A B S ↦ imp_congr_right fun _ ↦ ?_
  rw [blockCondIndep_of_hasLaw_iff hX_meas hX]

end LawTransfer

/-! ### 2. Main Theorem (Theorem 3): Gaussian Covariance Trees Are Faithful -/

section MainTheoremSection

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma induce_supportGraph_eq_supportGraph_submatrix
    (S : Matrix V V ℝ) (W : Set V) :
    (supportGraph S).induce W = supportGraph (S.submatrix (fun w : W ↦ w.1) (fun w : W ↦ w.1)) := by
  ext u v
  simp only [SimpleGraph.induce_adj, supportGraph_adj, Matrix.submatrix_apply, ne_eq]
  refine and_congr_left fun _ ↦ Subtype.coe_injective.ne_iff

/-- **Theorem 3 (dual formulation, Definition 6)**: for any nondegenerate
multivariate Gaussian `multivariateGaussian m S` (`S.PosDef`), if its covariance graph
`supportGraph S` is acyclic (i.e. a forest / union of tree connected components), then
`IsCovarianceFaithfulAlt` holds. -/
theorem isCovarianceFaithfulAlt_multivariateGaussian_of_isAcyclic (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosDef) (hAcyclic : (supportGraph S).IsAcyclic) :
    IsCovarianceFaithfulAlt
      (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S) (supportGraph S) := by
  intro A B S_sep hdisj
  refine ⟨isCovarianceGlobalMarkovAlt_multivariateGaussian m hS A B S_sep hdisj, fun hCI ↦ ?_⟩
  by_contra hnotSep
  unfold SimpleGraph.Separates SimpleGraph.SetSeparates at hnotSep
  simp only [not_forall, not_exists, not_and] at hnotSep
  obtain ⟨a, haA, b, hbB, w, hwAvoid⟩ := hnotSep
  obtain ⟨u', v', p, hu'A, hv'B, hp_avoid⟩ :=
    exists_minimal_subpath_avoiding haA hbB w.toPath fun z hz ↦
      hwAvoid z (w.support_toPath_subset_support hz)
  obtain ⟨C, hC_def⟩ : ∃ C : Set V, C = Set.univ \ (A ∪ B ∪ S_sep) := ⟨_, rfl⟩
  have hdisjC : IsPairwiseDisjoint A B C := hC_def ▸ hdisj.compl_union
  have huv' : u' ≠ v' := fun h ↦ Set.disjoint_left.mp hdisj.1 hu'A (h ▸ hv'B)
  have hu'C : u' ∉ C := fun h ↦ Set.disjoint_left.mp hdisjC.2.1 hu'A h
  have hv'C : v' ∉ C := fun h ↦ Set.disjoint_left.mp hdisjC.2.2 hv'B h
  rw [← hC_def] at hCI
  have hpairCI : blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v)
      (multivariateGaussian m S) {u'} {v'} C :=
    (blockCondIndep_multivariateGaussian_iff_forall_pair m hS hdisjC).mp hCI u' hu'A v' hv'B
  rw [blockCondIndep_pair_multivariateGaussian_iff_submatrix_inv_eq_zero m hS huv' hu'C hv'C]
    at hpairCI
  dsimp only at hpairCI
  let W : Set V := ({u', v'} : Set V) ∪ C
  have instFW : Fintype W := Fintype.ofFinite W
  rw [Subsingleton.elim (Fintype.ofFinite W) instFW] at hpairCI
  let u'₀ : W := ⟨u', Or.inl (Set.mem_insert u' {v'})⟩
  let v'₀ : W := ⟨v', Or.inl (Set.mem_insert_of_mem u' rfl)⟩
  let S_W : Matrix W W ℝ := S.submatrix (fun z : W ↦ z.1) (fun z : W ↦ z.1)
  have hS_W : S_W.PosDef := hS.submatrix Subtype.val_injective
  have hW_acyclic : (supportGraph S_W).IsAcyclic := by
    rw [← induce_supportGraph_eq_supportGraph_submatrix,
      SimpleGraph.isAcyclic_iff_subsingleton_path]
    intro u v
    refine ⟨fun p₁ p₂ ↦ ?_⟩
    have hp₁ : (p₁.1.map (SimpleGraph.Embedding.induce W).toHom).IsPath :=
      p₁.2.map (SimpleGraph.Embedding.induce (G := supportGraph S) W).injective
    have hp₂ : (p₂.1.map (SimpleGraph.Embedding.induce W).toHom).IsPath :=
      p₂.2.map (SimpleGraph.Embedding.induce (G := supportGraph S) W).injective
    have heq := (hAcyclic.subsingleton_path u.1 v.1).elim ⟨_, hp₁⟩ ⟨_, hp₂⟩
    have hwalk : p₁.1 = p₂.1 := by
      have hinj : ∀ {a c : W} (q₁ q₂ : ((supportGraph S).induce W).Walk a c),
          q₁.map (SimpleGraph.Embedding.induce W).toHom =
            q₂.map (SimpleGraph.Embedding.induce W).toHom → q₁ = q₂ := by
        intro a c q₁
        induction q₁ with
        | nil =>
          intro q₂ h
          cases q₂ with
          | nil => rfl
          | cons _ _ => cases h
        | @cons a b c _ q₁ ih =>
          intro q₂ h
          cases q₂ with
          | nil => cases h
          | @cons a' b' c' _ q₂ =>
            simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Embedding.coe_toHom,
              SimpleGraph.Walk.cons.injEq] at h
            obtain ⟨hb, htail⟩ := h
            obtain rfl : b = b' := Subtype.ext hb
            rw [ih q₂ (eq_of_heq htail)]
      exact hinj p₁.1 p₂.1 (congrArg Subtype.val heq)
    exact Subtype.ext hwalk
  have h_ind_eq : (supportGraph S).induce W = supportGraph S_W :=
    induce_supportGraph_eq_supportGraph_submatrix S W
  have hp_in_W : ∀ z ∈ p.1.support, z ∈ W := by
    intro z hz
    rcases hp_avoid z hz with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (hC_def ▸ h2)
  let p_ind_walk : ((supportGraph S).induce W).Walk u'₀ v'₀ :=
    p.1.induce W hp_in_W
  have hp_ind_path : p_ind_walk.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    refine List.Nodup.of_map Subtype.val ?_
    have hmap : p_ind_walk.map (SimpleGraph.Embedding.induce W).toHom = p.1 :=
      SimpleGraph.Walk.map_induce p.1 hp_in_W
    have hsupp : p_ind_walk.support.map Subtype.val = p.1.support := by
      have := congrArg SimpleGraph.Walk.support hmap
      rwa [SimpleGraph.Walk.support_map] at this
    rw [hsupp]
    exact p.2.support_nodup
  have h_path_congr : ∀ {G₁ G₂ : SimpleGraph W} (hG : G₁ = G₂) (q : G₁.Walk u'₀ v'₀),
      q.IsPath → (hG ▸ q).IsPath := by
    intro G₁ G₂ hG q hq
    subst hG
    exact hq
  let p_W_walk : (supportGraph S_W).Walk u'₀ v'₀ := h_ind_eq ▸ p_ind_walk
  have hp_W_path : p_W_walk.IsPath := h_path_congr h_ind_eq p_ind_walk hp_ind_path
  let p_W : (supportGraph S_W).Path u'₀ v'₀ := ⟨p_W_walk, hp_W_path⟩
  have huniq : pathFinset (supportGraph S_W) u'₀ v'₀ = {p_W} := by
    ext q
    simp only [mem_pathFinset, Finset.mem_singleton]
    exact ⟨fun _ ↦ (hW_acyclic.subsingleton_path u'₀ v'₀).elim q p_W, fun h ↦ by subst h; trivial⟩
  have hinv_eq : S_W⁻¹ u'₀ v'₀ =
      (-1 : ℝ) ^ p_W.1.length * pathWeight S_W p_W.1 *
        ((omitSubmatrix S_W p_W.1.support.toFinset).det / S_W.det) := by
    rw [inv_apply_eq_sum_path hS_W.isHermitian.isSymm u'₀ v'₀, huniq, Finset.sum_singleton]
  have hsign_ne : (-1 : ℝ) ^ p_W.1.length ≠ 0 := pow_ne_zero _ (by norm_num)
  have hwt_ne : pathWeight S_W p_W.1 ≠ 0 := pathWeight_ne_zero S_W p_W.1
  have homit_pos : 0 < (omitSubmatrix S_W p_W.1.support.toFinset).det :=
    (hS_W.submatrix Subtype.val_injective).det_pos
  have hSW_pos : 0 < S_W.det := hS_W.det_pos
  have hdiv_ne : (omitSubmatrix S_W p_W.1.support.toFinset).det / S_W.det ≠ 0 :=
    div_ne_zero homit_pos.ne' hSW_pos.ne'
  have hprod_ne : S_W⁻¹ u'₀ v'₀ ≠ 0 := by
    rw [hinv_eq]
    exact mul_ne_zero (mul_ne_zero hsign_ne hwt_ne) hdiv_ne
  exact hprod_ne hpairCI

/-- **Theorem 3 (forest / union of tree connected components)**: for any
nondegenerate multivariate Gaussian `multivariateGaussian m S` (`S.PosDef`), if its covariance
graph `supportGraph S` is a union of tree connected components (`IsAcyclic`), then
`multivariateGaussian m S` is covariance faithful to `supportGraph S`. -/
theorem isCovarianceFaithful_multivariateGaussian_of_isAcyclic (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosDef) (hAcyclic : (supportGraph S).IsAcyclic) :
    IsCovarianceFaithful
      (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S) (supportGraph S) :=
  (isCovarianceFaithful_iff_alt _ _ _).mpr
    (isCovarianceFaithfulAlt_multivariateGaussian_of_isAcyclic m hS hAcyclic)

/-- **Theorem 3 (tree case)**: every nondegenerate multivariate Gaussian
distribution `multivariateGaussian m S` (`S.PosDef`) whose covariance graph `supportGraph S` is a
tree (`IsTree`) is covariance faithful to `supportGraph S`. -/
theorem isCovarianceFaithful_multivariateGaussian_of_isTree (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosDef) (hTree : (supportGraph S).IsTree) :
    IsCovarianceFaithful
      (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S) (supportGraph S) :=
  isCovarianceFaithful_multivariateGaussian_of_isAcyclic m hS hTree.isAcyclic

/-- **Random-vector form of Theorem 3 (forest case)**: if `X` has law
`multivariateGaussian m S` (`S.PosDef`) and `supportGraph S` is acyclic, then `X` is covariance
faithful to `supportGraph S`. -/
theorem isCovarianceFaithful_of_hasLaw_multivariateGaussian_of_isAcyclic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ V} {m : EuclideanSpace ℝ V} {S : Matrix V V ℝ}
    (hS : S.PosDef) (hX_meas : Measurable X) (hX : HasLaw X (multivariateGaussian m S) P)
    (hAcyclic : (supportGraph S).IsAcyclic) :
    IsCovarianceFaithful (fun v ω ↦ X ω v) P (supportGraph S) :=
  (isCovarianceFaithful_of_hasLaw_iff hX_meas hX (supportGraph S)).mpr
    (isCovarianceFaithful_multivariateGaussian_of_isAcyclic m hS hAcyclic)

/-- **Random-vector form of Theorem 3 (tree case)**: if `X` has law
`multivariateGaussian m S` (`S.PosDef`) and `supportGraph S` is a tree, then `X` is covariance
faithful to `supportGraph S`. -/
theorem isCovarianceFaithful_of_hasLaw_multivariateGaussian_of_isTree
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ V} {m : EuclideanSpace ℝ V} {S : Matrix V V ℝ}
    (hS : S.PosDef) (hX_meas : Measurable X) (hX : HasLaw X (multivariateGaussian m S) P)
    (hTree : (supportGraph S).IsTree) :
    IsCovarianceFaithful (fun v ω ↦ X ω v) P (supportGraph S) :=
  isCovarianceFaithful_of_hasLaw_multivariateGaussian_of_isAcyclic hS hX_meas hX hTree.isAcyclic

end MainTheoremSection

/-! ### 3. Example 1 (Figures 1 and 2): Concrete 8-Vertex Gaussian Covariance Tree -/

section ExampleEightTree

/-- Boolean adjacency predicate for the 8-vertex covariance tree `G₀` in Example 1 (Figure 1),
with `0..7 : Fin 8` indexing vertices `1..8` and edges
`{0,1}, {1,2}, {2,3}, {2,4}, {3,5}, {4,6}, {6,7}`. -/
def exampleEightAdj (i j : Fin 8) : Bool :=
  (i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 0) ||
  (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 1) ||
  (i.val == 2 && j.val == 3) || (i.val == 3 && j.val == 2) ||
  (i.val == 2 && j.val == 4) || (i.val == 4 && j.val == 2) ||
  (i.val == 3 && j.val == 5) || (i.val == 5 && j.val == 3) ||
  (i.val == 4 && j.val == 6) || (i.val == 6 && j.val == 4) ||
  (i.val == 6 && j.val == 7) || (i.val == 7 && j.val == 6)

/-- The 8-vertex covariance tree `G₀` from Example 1 (Figure 1). -/
def exampleEightTree : SimpleGraph (Fin 8) where
  Adj i j := exampleEightAdj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelExampleEightTreeAdj : DecidableRel exampleEightTree.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (exampleEightAdj i j = true))

private def walkToZeroEight : ∀ i : Fin 8, exampleEightTree.Walk i 0
  | 0 => .nil
  | 1 => .cons (by decide : exampleEightTree.Adj 1 0) .nil
  | 2 => .cons (by decide : exampleEightTree.Adj 2 1)
      (.cons (by decide : exampleEightTree.Adj 1 0) .nil)
  | 3 => .cons (by decide : exampleEightTree.Adj 3 2)
      (.cons (by decide : exampleEightTree.Adj 2 1)
        (.cons (by decide : exampleEightTree.Adj 1 0) .nil))
  | 4 => .cons (by decide : exampleEightTree.Adj 4 2)
      (.cons (by decide : exampleEightTree.Adj 2 1)
        (.cons (by decide : exampleEightTree.Adj 1 0) .nil))
  | 5 => .cons (by decide : exampleEightTree.Adj 5 3)
      (.cons (by decide : exampleEightTree.Adj 3 2)
        (.cons (by decide : exampleEightTree.Adj 2 1)
          (.cons (by decide : exampleEightTree.Adj 1 0) .nil)))
  | 6 => .cons (by decide : exampleEightTree.Adj 6 4)
      (.cons (by decide : exampleEightTree.Adj 4 2)
        (.cons (by decide : exampleEightTree.Adj 2 1)
          (.cons (by decide : exampleEightTree.Adj 1 0) .nil)))
  | 7 => .cons (by decide : exampleEightTree.Adj 7 6)
      (.cons (by decide : exampleEightTree.Adj 6 4)
        (.cons (by decide : exampleEightTree.Adj 4 2)
          (.cons (by decide : exampleEightTree.Adj 2 1)
            (.cons (by decide : exampleEightTree.Adj 1 0) .nil))))

/-- `exampleEightTree` is connected. -/
lemma exampleEightTree_connected : exampleEightTree.Connected :=
  ⟨fun u v ↦ ((walkToZeroEight u).append (walkToZeroEight v).reverse).reachable⟩

private lemma not_reachable_of_side {G : SimpleGraph (Fin 8)} (side : Fin 8 → Bool)
    (hside : ∀ a b : Fin 8, G.Adj a b → side a = side b) {u v : Fin 8} (huv : side u ≠ side v) :
    ¬ G.Reachable u v := by
  rintro ⟨w⟩
  apply huv
  induction w with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    exact (hside a b hadj).trans (ih fun hbc ↦ huv ((hside a b hadj).trans hbc))

/-- `exampleEightTree` (Figure 1) is a tree. -/
theorem exampleEightTree_isTree : exampleEightTree.IsTree := by
  refine ⟨exampleEightTree_connected, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v hadj
  rw [SimpleGraph.isBridge_iff]
  fin_cases u <;> fin_cases v <;>
    simp only [exampleEightTree, exampleEightAdj] at hadj <;> try contradiction
  · exact not_reachable_of_side (fun x ↦ x.val == 0) (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val == 0) (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val ≤ 1) (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val ≤ 1) (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val == 3 || x.val == 5) (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val == 4 || x.val == 6 || x.val == 7)
      (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val == 3 || x.val == 5) (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val == 5) (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val == 4 || x.val == 6 || x.val == 7)
      (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val == 6 || x.val == 7) (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val == 5) (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val == 6 || x.val == 7) (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val == 7) (by decide) (by decide)
  · exact not_reachable_of_side (fun x ↦ x.val == 7) (by decide) (by decide)

/-- Explicit 8×8 covariance matrix on `exampleEightTree` (`1` on the diagonal, `1/4` on tree
edges, `0` elsewhere). -/
def exampleEightCov : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if exampleEightTree.Adj i j then 1 / 4 else 0

/-- `exampleEightCov` is symmetric positive definite. -/
theorem exampleEightCov_posDef : exampleEightCov.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleEightCov, exampleEightTree, exampleEightAdj]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_eight,
      exampleEightCov, exampleEightTree, exampleEightAdj]
    norm_num
    have hnonneg :
        0 ≤ (1 / 4) * (x 0 + x 1) ^ 2 + (1 / 4) * (x 1 + x 2) ^ 2 +
            (1 / 4) * (x 2 + x 3) ^ 2 + (1 / 4) * (x 2 + x 4) ^ 2 +
            (1 / 4) * (x 3 + x 5) ^ 2 + (1 / 4) * (x 4 + x 6) ^ 2 +
            (1 / 4) * (x 6 + x 7) ^ 2 +
            (3 / 4) * x 0 ^ 2 + (1 / 2) * x 1 ^ 2 + (1 / 4) * x 2 ^ 2 +
            (1 / 2) * x 3 ^ 2 + (1 / 2) * x 4 ^ 2 + (3 / 4) * x 5 ^ 2 +
            (1 / 2) * x 6 ^ 2 + (3 / 4) * x 7 ^ 2 := by positivity
    by_contra hle
    push Not at hle
    have heq0 :
        (1 / 4) * (x 0 + x 1) ^ 2 + (1 / 4) * (x 1 + x 2) ^ 2 +
        (1 / 4) * (x 2 + x 3) ^ 2 + (1 / 4) * (x 2 + x 4) ^ 2 +
        (1 / 4) * (x 3 + x 5) ^ 2 + (1 / 4) * (x 4 + x 6) ^ 2 +
        (1 / 4) * (x 6 + x 7) ^ 2 +
        (3 / 4) * x 0 ^ 2 + (1 / 2) * x 1 ^ 2 + (1 / 4) * x 2 ^ 2 +
        (1 / 2) * x 3 ^ 2 + (1 / 2) * x 4 ^ 2 + (3 / 4) * x 5 ^ 2 +
        (1 / 2) * x 6 ^ 2 + (3 / 4) * x 7 ^ 2 = 0 := by
      linarith [show x 0 * (x 0 + 1 / 4 * x 1) +
          x 1 * (1 / 4 * x 0 + x 1 + 1 / 4 * x 2) +
          x 2 * (1 / 4 * x 1 + x 2 + 1 / 4 * x 3 + 1 / 4 * x 4) +
          x 3 * (1 / 4 * x 2 + x 3 + 1 / 4 * x 5) +
          x 4 * (1 / 4 * x 2 + x 4 + 1 / 4 * x 6) +
          x 5 * (1 / 4 * x 3 + x 5) +
          x 6 * (1 / 4 * x 4 + x 6 + 1 / 4 * x 7) +
          x 7 * (1 / 4 * x 6 + x 7) =
        (1 / 4) * (x 0 + x 1) ^ 2 + (1 / 4) * (x 1 + x 2) ^ 2 +
          (1 / 4) * (x 2 + x 3) ^ 2 + (1 / 4) * (x 2 + x 4) ^ 2 +
          (1 / 4) * (x 3 + x 5) ^ 2 + (1 / 4) * (x 4 + x 6) ^ 2 +
          (1 / 4) * (x 6 + x 7) ^ 2 +
          (3 / 4) * x 0 ^ 2 + (1 / 2) * x 1 ^ 2 + (1 / 4) * x 2 ^ 2 +
          (1 / 2) * x 3 ^ 2 + (1 / 2) * x 4 ^ 2 + (3 / 4) * x 5 ^ 2 +
          (1 / 2) * x 6 ^ 2 + (3 / 4) * x 7 ^ 2 by ring]
    generalize ha0 : x 0 = a0, ha1 : x 1 = a1, ha2 : x 2 = a2, ha3 : x 3 = a3,
      ha4 : x 4 = a4, ha5 : x 5 = a5, ha6 : x 6 = a6, ha7 : x 7 = a7 at heq0
    have hsum_sq :
        a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 + a7 ^ 2 = 0 := by
      have h01 := sq_nonneg (a0 + a1)
      have h12 := sq_nonneg (a1 + a2)
      have h23 := sq_nonneg (a2 + a3)
      have h24 := sq_nonneg (a2 + a4)
      have h35 := sq_nonneg (a3 + a5)
      have h46 := sq_nonneg (a4 + a6)
      have h67 := sq_nonneg (a6 + a7)
      have h0 := sq_nonneg a0
      have h1 := sq_nonneg a1
      have h2 := sq_nonneg a2
      have h3 := sq_nonneg a3
      have h4 := sq_nonneg a4
      have h5 := sq_nonneg a5
      have h6 := sq_nonneg a6
      have h7 := sq_nonneg a7
      linarith
    clear heq0 hnonneg
    have h0 : x 0 = 0 := ha0 ▸ sq_eq_zero_iff.mp (by
      linarith [hsum_sq, sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3,
        sq_nonneg a4, sq_nonneg a5, sq_nonneg a6, sq_nonneg a7])
    have h1 : x 1 = 0 := ha1 ▸ sq_eq_zero_iff.mp (by
      linarith [hsum_sq, sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3,
        sq_nonneg a4, sq_nonneg a5, sq_nonneg a6, sq_nonneg a7])
    have h2 : x 2 = 0 := ha2 ▸ sq_eq_zero_iff.mp (by
      linarith [hsum_sq, sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3,
        sq_nonneg a4, sq_nonneg a5, sq_nonneg a6, sq_nonneg a7])
    have h3 : x 3 = 0 := ha3 ▸ sq_eq_zero_iff.mp (by
      linarith [hsum_sq, sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3,
        sq_nonneg a4, sq_nonneg a5, sq_nonneg a6, sq_nonneg a7])
    have h4 : x 4 = 0 := ha4 ▸ sq_eq_zero_iff.mp (by
      linarith [hsum_sq, sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3,
        sq_nonneg a4, sq_nonneg a5, sq_nonneg a6, sq_nonneg a7])
    have h5 : x 5 = 0 := ha5 ▸ sq_eq_zero_iff.mp (by
      linarith [hsum_sq, sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3,
        sq_nonneg a4, sq_nonneg a5, sq_nonneg a6, sq_nonneg a7])
    have h6 : x 6 = 0 := ha6 ▸ sq_eq_zero_iff.mp (by
      linarith [hsum_sq, sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3,
        sq_nonneg a4, sq_nonneg a5, sq_nonneg a6, sq_nonneg a7])
    have h7 : x 7 = 0 := ha7 ▸ sq_eq_zero_iff.mp (by
      linarith [hsum_sq, sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3,
        sq_nonneg a4, sq_nonneg a5, sq_nonneg a6, sq_nonneg a7])
    apply hx
    ext i
    fin_cases i <;> assumption

/-- The support graph of `exampleEightCov` is `exampleEightTree`. -/
theorem supportGraph_exampleEightCov : supportGraph exampleEightCov = exampleEightTree := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [supportGraph_adj, exampleEightCov, exampleEightTree, exampleEightAdj]

/-- In Example 1 (Figure 1), `V \ ({1, 2} ∪ {5} ∪ {3, 7, 8}) = {4, 6}`
(0-indexed `{3, 5}`) does not separate `{0, 1}` and `{4}` in `exampleEightTree`. -/
theorem exampleEight_not_separates :
    ¬ exampleEightTree.Separates ({0, 1} : Set (Fin 8)) {4} {3, 5} := by
  intro hsep
  let w : exampleEightTree.Walk 1 4 :=
    .cons (by decide : exampleEightTree.Adj 1 2)
      (.cons (by decide : exampleEightTree.Adj 2 4) .nil)
  obtain ⟨z, hz_supp, hzC⟩ := hsep (by simp : (1 : Fin 8) ∈ ({0, 1} : Set (Fin 8)))
    (by simp : (4 : Fin 8) ∈ ({4} : Set (Fin 8))) w
  simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff] at hz_supp hzC
  rcases hz_supp with rfl | rfl | rfl <;> simp at hzC

/-- By Theorem 3 applied to `exampleEightTree`, `(X_1, X_2)` and `X_5` are not
conditionally independent given `(X_3, X_7, X_8)` under `multivariateGaussian 0 exampleEightCov`. -/
theorem exampleEight_not_blockCondIndep :
    ¬ blockCondIndep (fun v (x : EuclideanSpace ℝ (Fin 8)) ↦ x v)
      (multivariateGaussian 0 exampleEightCov) ({0, 1} : Set (Fin 8)) {4} {2, 6, 7} := by
  have hfaith := isCovarianceFaithful_multivariateGaussian_of_isTree (0 : EuclideanSpace ℝ (Fin 8))
    exampleEightCov_posDef (supportGraph_exampleEightCov ▸ exampleEightTree_isTree)
  have hdisj : IsPairwiseDisjoint ({0, 1} : Set (Fin 8)) ({4} : Set (Fin 8)) {2, 6, 7} := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [Set.disjoint_left] <;> intro x hx <;> fin_cases x <;> simp at hx ⊢
  have hcompl : (Set.univ \ (({0, 1} : Set (Fin 8)) ∪ {4} ∪ {2, 6, 7})) = {3, 5} := by
    ext x
    fin_cases x <;> simp
  have hiff := hfaith ({0, 1} : Set (Fin 8)) {4} {2, 6, 7} hdisj
  rw [supportGraph_exampleEightCov, hcompl] at hiff
  exact fun hci ↦ exampleEight_not_separates (hiff.mpr hci)

end ExampleEightTree

/-! ### 4. Second Unnumbered Remark: Concentration Graph Marginalization Witness -/

section RemarkOneWitness

/-- Precision matrix for the 3-vertex path concentration graph `0 — 1 — 2` (second unnumbered
Remark, Section 4, `main.tex:538-539`). -/
def remarkOnePrecision : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 : ℝ), 1 / 3, 0; 1 / 3, 1, 1 / 3; 0, 1 / 3, 1]

/-- `remarkOnePrecision` is symmetric positive definite. -/
theorem remarkOnePrecision_posDef : remarkOnePrecision.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [remarkOnePrecision]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, remarkOnePrecision,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    norm_num
    have hnonneg :
        0 ≤ (1 / 3) * (x 0 + x 1) ^ 2 + (1 / 3) * (x 1 + x 2) ^ 2 +
            (2 / 3) * x 0 ^ 2 + (1 / 3) * x 1 ^ 2 + (2 / 3) * x 2 ^ 2 := by positivity
    by_contra hle
    push Not at hle
    have heq0 :
        (1 / 3) * (x 0 + x 1) ^ 2 + (1 / 3) * (x 1 + x 2) ^ 2 +
        (2 / 3) * x 0 ^ 2 + (1 / 3) * x 1 ^ 2 + (2 / 3) * x 2 ^ 2 = 0 := by
      linarith [show x 0 * (x 0 + 1 / 3 * x 1) + x 1 * (1 / 3 * x 0 + x 1 + 1 / 3 * x 2) +
          x 2 * (1 / 3 * x 1 + x 2) =
        (1 / 3) * (x 0 + x 1) ^ 2 + (1 / 3) * (x 1 + x 2) ^ 2 +
          (2 / 3) * x 0 ^ 2 + (1 / 3) * x 1 ^ 2 + (2 / 3) * x 2 ^ 2 by ring]
    have h0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
        sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
        sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
        sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    apply hx
    ext i
    fin_cases i <;> assumption

/-- Covariance matrix `remarkOneCov = remarkOnePrecision⁻¹`. -/
def remarkOneCov : Matrix (Fin 3) (Fin 3) ℝ :=
  remarkOnePrecision⁻¹

private lemma remarkOneCov_eq :
    remarkOneCov =
      !![(8 / 7 : ℝ), -3 / 7, 1 / 7; -3 / 7, 9 / 7, -3 / 7; 1 / 7, -3 / 7, 8 / 7] := by
  unfold remarkOneCov
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [remarkOnePrecision, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- **Second unnumbered Remark witness (Section 4, `main.tex:538-539`)**: for the 3-vertex path
concentration graph `0 — 1 — 2`, the induced subgraph of the concentration graph on `W = {0, 2}`
has no edge between `0` and `2`, whereas the concentration graph of the marginal vector `X_W` has
an edge between `0` and `2`. -/
theorem remarkOne_concentration_induced_ne :
    let W : Set (Fin 3) := {0, 2}
    have : Fintype W := Set.fintypeInsert 0 {2}
    let u₀ : W := ⟨0, Set.mem_insert 0 {2}⟩
    let v₀ : W := ⟨2, Set.mem_insert_of_mem 0 rfl⟩
    ¬ ((concentrationGraph (fun v (x : EuclideanSpace ℝ (Fin 3)) ↦ x v)
          (multivariateGaussian 0 remarkOneCov)).induce W).Adj u₀ v₀ ∧
      (concentrationGraph (fun w (y : EuclideanSpace ℝ W) ↦ y w)
          ((multivariateGaussian 0 remarkOneCov).map (restrictCoords W))).Adj u₀ v₀ := by
  intro W _ u₀ v₀
  have hS : remarkOneCov.PosDef := remarkOnePrecision_posDef.inv
  have hS_inv : remarkOneCov⁻¹ = remarkOnePrecision :=
    Matrix.nonsing_inv_nonsing_inv remarkOnePrecision (isUnit_iff_ne_zero.mpr
      remarkOnePrecision_posDef.det_pos.ne')
  constructor
  · rw [SimpleGraph.induce_adj, concentrationGraph_multivariateGaussian_eq 0 hS, hS_inv,
      supportGraph_adj]
    simp [remarkOnePrecision, u₀, v₀]
  · rw [map_restrictCoords_multivariateGaussian 0 hS.posSemidef W,
      concentrationGraph_multivariateGaussian_eq _ (hS.submatrix Subtype.val_injective),
      supportGraph_adj]
    refine ⟨by decide, ?_⟩
    let S_W := remarkOneCov.submatrix (Subtype.val : W → Fin 3) (Subtype.val : W → Fin 3)
    have hSW_inv : S_W⁻¹ = Matrix.of fun a b : W ↦ if a = b then (8 / 9 : ℝ) else -1 / 9 := by
      refine Matrix.inv_eq_right_inv ?_
      have hW_elems : (Finset.univ : Finset W) = {u₀, v₀} := by
        ext ⟨x, hx⟩
        fin_cases x <;> simp [W, u₀, v₀] at hx ⊢
      ext a b
      simp only [Matrix.mul_apply, hW_elems, Finset.sum_pair (by decide : u₀ ≠ v₀),
        S_W, Matrix.submatrix_apply, remarkOneCov_eq, Matrix.one_apply, Matrix.of_apply]
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;> simp [W, u₀, v₀] at ha hb ⊢ <;> norm_num
    change S_W⁻¹ u₀ v₀ ≠ 0 ∧ S_W⁻¹ v₀ u₀ ≠ 0
    rw [hSW_inv]
    simp [u₀, v₀]

end RemarkOneWitness

/-! ### 5. Compiling Counterexamples for Formalization Notes -/

section ErrataCounterexamples

/-- **Formalization Note 1 (Theorem 4, `main.tex:319, 321`)**: on the 2×2 symmetric
positive-definite matrix `M = !![1, 1/2; 1/2, 1]`, the unique simple path `p` from `0` to `1` in
`supportGraph M` has length `|p| = 1`, and `M⁻¹ 0 1 = -2/3`, whereas the paper's sign
`(-1) ^ (|p| + 1)` yields `+2/3 ≠ -2/3`. -/
theorem errata_kgraphs_sign_counterexample :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (p : (supportGraph M).Path 0 1),
      M.PosDef ∧
      M⁻¹ 0 1 = -2 / 3 ∧
      (-1 : ℝ) ^ (p.1.length + 1) * pathWeight M p.1 *
        ((omitSubmatrix M p.1.support.toFinset).det / M.det) = 2 / 3 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1 / 2; 1 / 2, 1]
  have hM_pd : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, M,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      norm_num
      have hnonneg :
          0 ≤ (1 / 2) * (x 0 + x 1) ^ 2 + (1 / 2) * x 0 ^ 2 + (1 / 2) * x 1 ^ 2 := by positivity
      by_contra hle
      push Not at hle
      have heq0 : (1 / 2) * (x 0 + x 1) ^ 2 + (1 / 2) * x 0 ^ 2 + (1 / 2) * x 1 ^ 2 = 0 := by
        linarith [show x 0 * (x 0 + 1 / 2 * x 1) + x 1 * (1 / 2 * x 0 + x 1) =
          (1 / 2) * (x 0 + x 1) ^ 2 + (1 / 2) * x 0 ^ 2 + (1 / 2) * x 1 ^ 2 by ring]
      have h0 : x 0 = 0 := by
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
      apply hx
      ext i
      fin_cases i <;> assumption
  have hadj : (supportGraph M).Adj 0 1 := by
    simp [supportGraph_adj, M]
  let p : (supportGraph M).Path 0 1 :=
    ⟨hadj.toWalk, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp)⟩
  have hMinv : M⁻¹ = !![(4 / 3 : ℝ), -2 / 3; -2 / 3, 4 / 3] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdetM : M.det = 3 / 4 := by
    simp [Matrix.det_fin_two, M]
    norm_num
  have homit_empty : IsEmpty {x : Fin 2 // x ∉ p.1.support.toFinset} := by
    refine ⟨fun ⟨x, hx⟩ ↦ hx ?_⟩
    fin_cases x <;> simp [p]
  have hdet_omit : (omitSubmatrix M p.1.support.toFinset).det = 1 :=
    Matrix.det_eq_one_of_card_eq_zero (Fintype.card_eq_zero)
  refine ⟨M, p, hM_pd, ?_, ?_⟩
  · rw [hMinv]
    simp
  · rw [hdet_omit, hdetM]
    simp [p, pathWeight_cons, pathWeight_nil, M]
    norm_num

/-- **Formalization Note 2 (first unnumbered Remark, Section 4, `main.tex:385-389`)**: on the
6-cycle `C_6` (`|V| = 2k` with `k = 3` odd) with symmetric positive-definite covariance matrix `S`
having diagonal `1` and cycle-edge entries `1/4 > 0`, both paths between `0` and `1` have odd
length (`1` and `5`), so `(-1)^|p_i| = -1` and `S⁻¹ 0 1 = -14 / 45 < 0`, contradicting the
positive-sum display in the first unnumbered Remark. -/
theorem errata_even_cycle_sign_counterexample :
    ∃ S : Matrix (Fin 6) (Fin 6) ℝ,
      S.PosDef ∧
      (∀ i j : Fin 6, 0 ≤ S i j) ∧
      (∀ i j : Fin 6, (supportGraph S).Adj i j ↔
        (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val) ∧
      S⁻¹ 0 1 < 0 := by
  let S : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun i j : Fin 6 ↦
      if i = j then 1
      else if (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val then 1 / 4
      else 0
  have hS_pd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [S]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_six, S]
      norm_num
      have hnonneg :
          0 ≤ (1 / 4) * (x 0 + x 1) ^ 2 + (1 / 4) * (x 1 + x 2) ^ 2 +
              (1 / 4) * (x 2 + x 3) ^ 2 + (1 / 4) * (x 3 + x 4) ^ 2 +
              (1 / 4) * (x 4 + x 5) ^ 2 + (1 / 4) * (x 5 + x 0) ^ 2 +
              (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) :=
        by positivity
      by_contra hle
      push Not at hle
      have heq0 :
          (1 / 4) * (x 0 + x 1) ^ 2 + (1 / 4) * (x 1 + x 2) ^ 2 +
          (1 / 4) * (x 2 + x 3) ^ 2 + (1 / 4) * (x 3 + x 4) ^ 2 +
          (1 / 4) * (x 4 + x 5) ^ 2 + (1 / 4) * (x 5 + x 0) ^ 2 +
          (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) = 0 := by
        linarith [show x 0 * (x 0 + 1 / 4 * x 1 + 1 / 4 * x 5) +
            x 1 * (1 / 4 * x 0 + x 1 + 1 / 4 * x 2) +
            x 2 * (1 / 4 * x 1 + x 2 + 1 / 4 * x 3) +
            x 3 * (1 / 4 * x 2 + x 3 + 1 / 4 * x 4) +
            x 4 * (1 / 4 * x 3 + x 4 + 1 / 4 * x 5) +
            x 5 * (1 / 4 * x 0 + 1 / 4 * x 4 + x 5) =
          (1 / 4) * (x 0 + x 1) ^ 2 + (1 / 4) * (x 1 + x 2) ^ 2 +
            (1 / 4) * (x 2 + x 3) ^ 2 + (1 / 4) * (x 3 + x 4) ^ 2 +
            (1 / 4) * (x 4 + x 5) ^ 2 + (1 / 4) * (x 5 + x 0) ^ 2 +
            (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) by ring]
      have hsq_all :
          x 0 ^ 2 = 0 ∧ x 1 ^ 2 = 0 ∧ x 2 ^ 2 = 0 ∧
          x 3 ^ 2 = 0 ∧ x 4 ^ 2 = 0 ∧ x 5 ^ 2 = 0 := by
        have h01 := sq_nonneg (x 0 + x 1)
        have h12 := sq_nonneg (x 1 + x 2)
        have h23 := sq_nonneg (x 2 + x 3)
        have h34 := sq_nonneg (x 3 + x 4)
        have h45 := sq_nonneg (x 4 + x 5)
        have h50 := sq_nonneg (x 5 + x 0)
        have h0 := sq_nonneg (x 0)
        have h1 := sq_nonneg (x 1)
        have h2 := sq_nonneg (x 2)
        have h3 := sq_nonneg (x 3)
        have h4 := sq_nonneg (x 4)
        have h5 := sq_nonneg (x 5)
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      rcases hsq_all with ⟨h0, h1, h2, h3, h4, h5⟩
      apply hx
      ext i
      fin_cases i
      · exact sq_eq_zero_iff.mp h0
      · exact sq_eq_zero_iff.mp h1
      · exact sq_eq_zero_iff.mp h2
      · exact sq_eq_zero_iff.mp h3
      · exact sq_eq_zero_iff.mp h4
      · exact sq_eq_zero_iff.mp h5
  let T : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun i j : Fin 6 ↦
      if i = j then 52 / 45
      else if (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val then -14 / 45
      else if (i.val + 2) % 6 = j.val ∨ (j.val + 2) % 6 = i.val then 4 / 45
      else -2 / 45
  have hSinv : S⁻¹ = T := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, T, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num
  refine ⟨S, hS_pd, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [S]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [supportGraph_adj, S]
  · rw [hSinv]
    simp [T]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_0912_2407
