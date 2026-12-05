module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Arthur, Rajeev Motwani, Aneesh
   Sharma, Ying Xu, "Pricing strategies for viral marketing on Social Networks",
   arXiv:0902.3485, https://arxiv.org/abs/0902.3485. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0902_3485.Percolation
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Layer Vertex-Cover Reduction Graph, Lemma 7, and Lemma 8 (Appendix 6.1)

This module formalizes the four-layer reduction graph `fourLayerGraph G' k` (`main.tex:1035-1065`),
**Lemma 7** (`\label{lem:v2}`, `main.tex:1076-1099`), and **Lemma 8** (`\label{lem:v1}`,
`main.tex:1108-1132`) of Arthur, Motwani, Sharma, and Xu, *"Pricing strategies for viral marketing
on Social Networks"* (`arXiv:0902.3485`), for `d`-regular graphs `G'` (`d ≥ 1`), together with the
compiling counterexample `lemma8_fails_nonregular_bounded_degree` demonstrating that regularity
(used in `main.tex:1042, 1126-1128`) is necessary for Lemma 8.

## Main definitions

* `Papers.arxiv_0902_3485.FourLayerVertex`: vertex type `{s} ⊔ V₁ ⊔ V₂ ⊔ V₃` for the four-layer
  reduction graph associated with a finite graph `G'` and leaf multiplicity `k`.
* `Papers.arxiv_0902_3485.fourLayerGraph`: the four-layer graph `G(G', k)`.
* `Papers.arxiv_0902_3485.IsVertexCover`: predicate that `C : Finset V'` covers every edge of
  `G'`.
* `Papers.arxiv_0902_3485.minVertexCoverCard`: minimum cardinality of a vertex cover of `G'`.

## Main results

* `Papers.arxiv_0902_3485.fourLayer_opt_v2_free_and_covered`: **Lemma 7** — in every optimal
  two-coupon binary strategy on `fourLayerGraph G' (20 * d)` with `p = 1 / (4 * d)` (`G'`
  `d`-regular, `d ≥ 1`), every vertex in `V₂` is free and adjacent to a free vertex in `V₁`, and
  every vertex in `V₃` is full-price.
* `Papers.arxiv_0902_3485.fourLayer_expectedRevenue_of_vertexCover`: exact closed-form revenue
  `(|V₁| - |C|) * (1 - (1 - p)^(d + 1)) + p * k * |E(G')|` when `C ⊆ V₁` is a vertex cover,
  `V₂` is free, and `V₃` is full-price.
* `Papers.arxiv_0902_3485.fourLayer_opt_isMinVertexCover`: **Lemma 8** — the free vertices in
  `V₁` chosen by any optimal two-coupon binary strategy form a minimum vertex cover of `G'`.
* `Papers.arxiv_0902_3485.fourLayer_optNonAdaptiveRevenue_eq`: exact optimal non-adaptive
  revenue `(|V'| - τ(G')) * (1 - (1 - 1 / (4 * d))^(d + 1)) + 5 * |E(G')|`.
* `Papers.arxiv_0902_3485.lemma8_fails_nonregular_bounded_degree`: explicit 11-vertex graph of
  maximum degree `4` where a non-minimum vertex cover of size `4` strictly beats the unique
  minimum vertex cover of size `3` (`289201 / 1048576 > 253952 / 1048576`).
-/

public section

namespace Papers.arxiv_0902_3485

open SimpleGraph MeasureTheory Cslib.GameTheory.Network

universe u

/-! ### Four-Layer Reduction Graph Construction -/

/-- Vertex type of the four-layer reduction graph (`main.tex:1035-1048`):
- `seed`: singleton initial seed `s`;
- `layer1 v`: vertex `v ∈ V₁ = V(G')`;
- `layer2 e`: edge-vertex `e ∈ V₂ = E(G')`;
- `layer3 e j`: `j`-th pendant leaf of `e` in `W_e ⊆ V₃` (`j : Fin k`). -/
inductive FourLayerVertex {V' : Type u} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k : ℕ) : Type u
  | seed : FourLayerVertex G' k
  | layer1 : V' → FourLayerVertex G' k
  | layer2 : G'.edgeFinset → FourLayerVertex G' k
  | layer3 : G'.edgeFinset → Fin k → FourLayerVertex G' k

/-- Equivalence between `FourLayerVertex G' k` and an explicit sum-product type. -/
def fourLayerVertexEquiv {V' : Type u} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k : ℕ) :
    FourLayerVertex G' k ≃ Unit ⊕ V' ⊕ G'.edgeFinset ⊕ (G'.edgeFinset × Fin k) where
  toFun
    | .seed => Sum.inl ()
    | .layer1 v => Sum.inr (Sum.inl v)
    | .layer2 e => Sum.inr (Sum.inr (Sum.inl e))
    | .layer3 e j => Sum.inr (Sum.inr (Sum.inr (e, j)))
  invFun
    | Sum.inl () => .seed
    | Sum.inr (Sum.inl v) => .layer1 v
    | Sum.inr (Sum.inr (Sum.inl e)) => .layer2 e
    | Sum.inr (Sum.inr (Sum.inr (e, j))) => .layer3 e j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | v | e | ⟨e, j⟩ <;> rfl

instance instDecidableEqFourLayerVertex {V' : Type u} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k : ℕ) :
    DecidableEq (FourLayerVertex G' k) := fun a b ↦
  decidable_of_iff (fourLayerVertexEquiv G' k a = fourLayerVertexEquiv G' k b)
    (fourLayerVertexEquiv G' k).apply_eq_iff_eq

instance instFintypeFourLayerVertex {V' : Type u} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k : ℕ) : Fintype (FourLayerVertex G' k) :=
  Fintype.ofEquiv _ (fourLayerVertexEquiv G' k).symm

/-- The four-layer reduction graph `G(G', k)` (`main.tex:1035-1065`):
- `seed` is adjacent to every `layer1 v`;
- `layer1 v` is adjacent to `layer2 e` iff `v ∈ e.1`;
- `layer2 e` is adjacent to `layer3 e j` for every `j : Fin k`. -/
@[expose] def fourLayerGraph {V' : Type u} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k : ℕ) :
    SimpleGraph (FourLayerVertex G' k) where
  Adj x y :=
    match x, y with
    | .seed, .layer1 _ => True
    | .layer1 _, .seed => True
    | .layer1 v, .layer2 e => v ∈ e.1
    | .layer2 e, .layer1 v => v ∈ e.1
    | .layer2 e, .layer3 e' _ => e = e'
    | .layer3 e' _, .layer2 e => e = e'
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

instance instDecidableRelFourLayerGraph {V' : Type u} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (k : ℕ) :
    DecidableRel (fourLayerGraph G' k).Adj := fun x y ↦ by
  cases x <;> cases y <;> dsimp only [fourLayerGraph] <;> infer_instance

/-- Adjacency characterization in `fourLayerGraph G' k`. -/
theorem fourLayerGraph_adj_iff {V' : Type u} [Fintype V'] [DecidableEq V']
    {G' : SimpleGraph V'} [DecidableRel G'.Adj] {k : ℕ}
    {x y : FourLayerVertex G' k} :
    (fourLayerGraph G' k).Adj x y ↔
      (x = .seed ∧ ∃ u, y = .layer1 u) ∨
      (y = .seed ∧ ∃ u, x = .layer1 u) ∨
      (∃ u e, x = .layer1 u ∧ y = .layer2 e ∧ u ∈ e.1) ∨
      (∃ u e, y = .layer1 u ∧ x = .layer2 e ∧ u ∈ e.1) ∨
      (∃ e j, x = .layer2 e ∧ y = .layer3 e j) ∨
      (∃ e j, y = .layer2 e ∧ x = .layer3 e j) := by
  cases x <;> cases y <;> simp [fourLayerGraph, eq_comm]

/-- Vertex cover predicate on a finite simple graph `G'`. -/
def IsVertexCover {V' : Type u} (G' : SimpleGraph V') (C : Finset V') : Prop :=
  ∀ u v : V', G'.Adj u v → u ∈ C ∨ v ∈ C

/-- Characterization of `IsVertexCover G' C`. -/
theorem isVertexCover_iff {V' : Type u} {G' : SimpleGraph V'} {C : Finset V'} :
    IsVertexCover G' C ↔ ∀ u v : V', G'.Adj u v → u ∈ C ∨ v ∈ C :=
  Iff.rfl

/-- Minimum cardinality of a vertex cover of `G'`. -/
noncomputable def minVertexCoverCard {V' : Type u} [Fintype V'] (G' : SimpleGraph V') : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset V')).filter fun C ↦ IsVertexCover G' C).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u _ _ ↦ Or.inl (Finset.mem_univ u)⟩⟩
    Finset.card

theorem minVertexCoverCard_le {V' : Type u} [Fintype V'] {G' : SimpleGraph V'} {C : Finset V'}
    (hC : IsVertexCover G' C) : minVertexCoverCard G' ≤ C.card := by
  classical
  unfold minVertexCoverCard
  exact Finset.inf'_le Finset.card (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)

theorem minVertexCoverCard_le_card {V' : Type u} [Fintype V'] (G' : SimpleGraph V') :
    minVertexCoverCard G' ≤ Fintype.card V' := by
  simpa using minVertexCoverCard_le (G' := G') (C := Finset.univ)
    (fun u _ _ ↦ Or.inl (Finset.mem_univ u))

theorem exists_minVertexCover {V' : Type u} [Fintype V'] (G' : SimpleGraph V') :
    ∃ C : Finset V', IsVertexCover G' C ∧ C.card = minVertexCoverCard G' := by
  classical
  unfold minVertexCoverCard
  let S : Finset (Finset V') := (Finset.univ : Finset (Finset V')).filter (IsVertexCover G')
  have hS : S.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u _ _ ↦ Or.inl (Finset.mem_univ u)⟩⟩
  obtain ⟨C, hCmem, hCeq⟩ := Finset.exists_mem_eq_inf' hS Finset.card
  exact ⟨C, (Finset.mem_filter.mp hCmem).2, hCeq.symm⟩

theorem isVertexCover_iff_edgeFinset {V' : Type u} [Fintype V']
    {G' : SimpleGraph V'} [DecidableRel G'.Adj] {C : Finset V'} :
    IsVertexCover G' C ↔ ∀ e : G'.edgeFinset, ∃ u ∈ C, u ∈ e.1 := by
  classical
  constructor
  · intro hC e
    have he := SimpleGraph.mem_edgeFinset.mp e.2
    induction h : e.1 using Sym2.ind with
    | _ u v =>
      rw [h] at he
      rcases hC u v he with hu | hv
      · exact ⟨u, hu, by simp⟩
      · exact ⟨v, hv, by simp⟩
  · intro h u v huv
    let e : G'.edgeFinset := ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv⟩
    obtain ⟨w, hwC, hwe⟩ := h e
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact Or.inl hwC
    · exact Or.inr hwC

/-! ### Pendant-Leaf Independence and Degree Lemmas on `fourLayerGraph` -/

section FourLayerAnalysis

variable {V' : Type u} [Fintype V'] [DecidableEq V']
  (G' : SimpleGraph V') [DecidableRel G'.Adj] (k : ℕ)

/-- Every `layer3 e j` has unique neighbor `layer2 e` in `fourLayerGraph G' k`. -/
private lemma fourLayer_adj_layer3_iff (e : G'.edgeFinset) (j : Fin k)
    (x : FourLayerVertex G' k) :
    (fourLayerGraph G' k).Adj x (.layer3 e j) ↔ x = .layer2 e := by
  cases x <;> simp [fourLayerGraph, eq_comm]

/-- A non-adaptive `ICM` cascade's activation of `layer2 e` does not depend on the edge threshold
`ω (layer2 e, layer3 e j)`. -/
private lemma fourLayer_liveReachable_update_layer3
    (σ : NonAdaptiveStrategy (FourLayerVertex G' k) (Set.Icc (0 : ℝ) 1))
    (e : G'.edgeFinset) (j : Fin k) (ω : FourLayerVertex G' k × FourLayerVertex G' k → ℝ) (z : ℝ) :
    LiveReachable (fourLayerGraph G' k) {.seed} σ
        (Function.update ω (.layer2 e, .layer3 e j) z) (.layer2 e) ↔
      LiveReachable (fourLayerGraph G' k) {.seed} σ ω (.layer2 e) := by
  have himp : ∀ (ω₁ ω₂ : FourLayerVertex G' k × FourLayerVertex G' k → ℝ),
      (∀ edge, edge ≠ (.layer2 e, .layer3 e j) → ω₁ edge = ω₂ edge) →
      ∀ x, LiveReachable (fourLayerGraph G' k) {.seed} σ ω₁ x →
        LiveReachable (fourLayerGraph G' k) {.seed} σ ω₂
          (if x = .layer3 e j then .layer2 e else x) := by
    intro ω₁ ω₂ heq x hx
    induction hx with
    | seed hu =>
      have hu' : _ = FourLayerVertex.seed := Finset.mem_singleton.mp hu
      subst hu'
      simpa using LiveReachable.seed (Finset.mem_singleton_self _)
    | @step a b _ hab hlive ih =>
      by_cases hb : b = .layer3 e j
      · subst hb
        have ha : a = .layer2 e := (fourLayer_adj_layer3_iff G' k e j a).mp hab
        subst ha
        simpa using ih
      · simp only [hb, ↓reduceIte]
        by_cases ha : a = .layer3 e j
        · subst ha
          have hb2 : b = .layer2 e := (fourLayer_adj_layer3_iff G' k e j b).mp hab.symm
          subst hb2
          simpa using ih
        · simp only [ha, ↓reduceIte] at ih
          refine .step ih hab ?_
          have hne : (a, b) ≠ (.layer2 e, .layer3 e j) := fun h ↦ hb (congrArg Prod.snd h)
          rwa [← heq (a, b) hne]
  constructor
  · intro h
    simpa using himp _ ω (fun edge hne ↦ Function.update_of_ne hne z ω) (.layer2 e) h
  · intro h
    simpa using himp ω _ (fun edge hne ↦ (Function.update_of_ne hne z ω).symm) (.layer2 e) h

/-- Exact activation probability of a full-price `layer3 e j` vertex:
`p * Pr[layer2 e ∈ finalActive]`. -/
private lemma fourLayer_layer3_prob_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (isFree : FourLayerVertex G' k → Bool) (e : G'.edgeFinset) (j : Fin k)
    (hfull : isFree (.layer3 e j) = false) :
    let M : BuyerModel.{u} := icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)
    let σ := twoCouponStrategy p hp0 hp1 isFree
    (thresholdMeasure (FourLayerVertex G' k × FourLayerVertex G' k)).real
        {ω | .layer3 e j ∈ finalActive M (fourLayerGraph G' k) {.seed} σ.toAdaptive ω} =
      p * (thresholdMeasure (FourLayerVertex G' k × FourLayerVertex G' k)).real
        {ω | .layer2 e ∈ finalActive M (fourLayerGraph G' k) {.seed} σ.toAdaptive ω} := by
  intro M σ
  let G := fourLayerGraph G' k
  let edge0 : FourLayerVertex G' k × FourLayerVertex G' k := (.layer2 e, .layer3 e j)
  let A₂ : Set (FourLayerVertex G' k × FourLayerVertex G' k → ℝ) :=
    {ω | .layer2 e ∈ finalActive M G {.seed} σ.toAdaptive ω}
  let A₃ : Set (FourLayerVertex G' k × FourLayerVertex G' k → ℝ) :=
    {ω | .layer3 e j ∈ finalActive M G {.seed} σ.toAdaptive ω}
  have hA₂ : MeasurableSet A₂ :=
    measurableSet_mem_finalActive M G {.seed} σ.toAdaptive (.layer2 e)
  have hA₃ : MeasurableSet A₃ :=
    measurableSet_mem_finalActive M G {.seed} σ.toAdaptive (.layer3 e j)
  have hiff : ∀ ω, ω ∈ A₃ ↔ ω ∈ A₂ ∧ ω edge0 ≤ p := fun ω ↦ by
    simp only [A₂, A₃, Set.mem_ofPred_eq]
    rw [mem_finalActive_icm_iff_liveReachable, mem_finalActive_icm_iff_liveReachable]
    constructor
    · intro h
      cases h with
      | seed hs => exact absurd (Finset.mem_singleton.mp hs) (by simp)
      | @step u _ hu hadj hlive =>
        have hu2 : u = .layer2 e := (fourLayer_adj_layer3_iff G' k e j u).mp hadj
        subst hu2
        refine ⟨hu, ?_⟩
        dsimp only [σ] at hlive
        rw [twoCouponStrategy_val, hfull] at hlive
        exact hlive.resolve_left (ne_of_lt hp1)
    · rintro ⟨hu, hle⟩
      refine .step hu (show G.Adj (.layer2 e) (.layer3 e j) from rfl) (Or.inr ?_)
      dsimp only [σ]
      rw [twoCouponStrategy_val, hfull]
      exact hle
  let Φ (ω : FourLayerVertex G' k × FourLayerVertex G' k → ℝ) (z : ℝ) : ℝ :=
    if ω ∈ A₂ ∧ z ≤ p then 1 else 0
  have hΦ_inv : ∀ ω z, Φ (Function.update ω edge0 z) = Φ ω := by
    intro ω z; funext z'
    have hmem : Function.update ω edge0 z ∈ A₂ ↔ ω ∈ A₂ := by
      simp only [A₂, Set.mem_ofPred_eq]
      rw [mem_finalActive_icm_iff_liveReachable, mem_finalActive_icm_iff_liveReachable]
      exact fourLayer_liveReachable_update_layer3 G' k σ e j ω z
    simp only [Φ, hmem]
  have hΦ_eq : ∀ ω, A₃.indicator (fun _ ↦ (1 : ℝ)) ω = Φ ω (ω edge0) := fun ω ↦ by
    simp only [Set.indicator, Φ, hiff ω]
  have hint : Integrable (fun ω ↦ Φ ω (ω edge0))
      (thresholdMeasure (FourLayerVertex G' k × FourLayerVertex G' k)) := by
    have heq : (fun ω ↦ Φ ω (ω edge0)) = A₃.indicator (fun _ ↦ (1 : ℝ)) :=
      funext fun ω ↦ (hΦ_eq ω).symm
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator hA₃
  have hI := MeasureTheory.integral_apply_eval_eq_integral_integral
    (μ := fun _ : FourLayerVertex G' k × FourLayerVertex G' k ↦ unitMeasure)
    (i := edge0) (Φ := Φ) hΦ_inv (by simpa [thresholdMeasure_def] using hint)
  have hL : (thresholdMeasure _).real A₃ =
      ∫ ω, Φ ω (ω edge0) ∂(thresholdMeasure (FourLayerVertex G' k × FourLayerVertex G' k)) := by
    rw [← mul_one ((thresholdMeasure _).real A₃), ← smul_eq_mul,
      ← integral_indicator_const (1 : ℝ) hA₃]
    exact integral_congr_ae (Filter.Eventually.of_forall hΦ_eq)
  rw [hL, thresholdMeasure_def, hI]
  have hinner : ∀ ω, ∫ z, Φ ω z ∂unitMeasure = A₂.indicator (fun _ ↦ p) ω := fun ω ↦ by
    by_cases hω : ω ∈ A₂
    · have hfn : (fun z ↦ Φ ω z) = fun z ↦ if z ≤ p then (1 : ℝ) else 0 := by
        ext z; simp [Φ, hω]
      rw [hfn, integral_unitMeasure_ite_le hp0.le hp1.le]
      simp [Set.indicator, hω]
    · have hfn : (fun z ↦ Φ ω z) = fun _ ↦ (0 : ℝ) := by
        ext z; simp [Φ, hω]
      rw [hfn, integral_zero]
      simp [Set.indicator, hω]
  simp_rw [hinner]
  rw [← thresholdMeasure_def, integral_indicator_const p hA₂, smul_eq_mul, mul_comm]

/-- Any `layer1 u` vertex of a `d`-regular graph `G'` has exactly `d + 1` neighbors in
`fourLayerGraph G' k`: `seed` and the `d` edge-vertices `layer2 e` incident to `u`. -/
private lemma fourLayer_layer1_neighborFinset_card {d : ℕ}
    (hreg : ∀ v : V', G'.degree v = d) (u : V') :
    ((fourLayerGraph G' k).neighborFinset (.layer1 u)).card = d + 1 := by
  classical
  have hnb : (fourLayerGraph G' k).neighborFinset (.layer1 u) =
      insert .seed ((Finset.univ.filter fun e : G'.edgeFinset ↦ u ∈ e.1).image .layer2) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
    cases x with
    | seed => simp [fourLayerGraph]
    | layer1 _ => simp [fourLayerGraph]
    | layer2 e => simp [fourLayerGraph]
    | layer3 _ _ => simp [fourLayerGraph]
  have hcard_inc : (Finset.univ.filter fun e : G'.edgeFinset ↦ u ∈ e.1).card = G'.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun e he ↦
        (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2).choose) ?_ ?_ ?_
    · intro e he
      have hu : u ∈ e.1 := (Finset.mem_filter.mp he).2
      have hspec : s(u, (Sym2.mem_iff_exists.mp hu).choose) = e.1 :=
        (Sym2.mem_iff_exists.mp hu).choose_spec.symm
      have hadj : G'.Adj u (Sym2.mem_iff_exists.mp hu).choose := by
        have := SimpleGraph.mem_edgeFinset.mp e.2
        rwa [← hspec] at this
      exact (SimpleGraph.mem_neighborFinset G' u _).mpr hadj
    · intro e₁ he₁ e₂ he₂ heq
      have h1 : s(u, (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₁).2).choose) = e₁.1 :=
        (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₁).2).choose_spec.symm
      have h2 : s(u, (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₂).2).choose) = e₂.1 :=
        (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₂).2).choose_spec.symm
      exact Subtype.ext (h1.symm.trans ((congrArg (fun w ↦ s(u, w)) heq).trans h2))
    · intro w hw
      have huw : G'.Adj u w := (SimpleGraph.mem_neighborFinset G' u w).mp hw
      let e : G'.edgeFinset := ⟨s(u, w), SimpleGraph.mem_edgeFinset.mpr huw⟩
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [e]⟩, ?_⟩
      have hspec := (Sym2.mem_iff_exists.mp (show u ∈ e.1 by simp [e])).choose_spec
      rcases Sym2.eq_iff.mp hspec with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h.symm
      · exact (huw.ne h2.symm).elim
  rw [hnb, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), hcard_inc, hreg u]

/-! ### Lemma 7: Optimal Strategies Make Every `V₂` Vertex Free and Covered, and Every `V₃` Full -/

private lemma fourLayer_p_bounds {d : ℕ} (hd : 1 ≤ d) :
    (0 : ℝ) < 1 / (4 * (d : ℝ)) ∧ (1 : ℝ) / (4 * (d : ℝ)) < 1 := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

private lemma expectedRevenue_twoCouponStrategy_congr_nonSeed {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (isFree₁ isFree₂ : FourLayerVertex G' k → Bool)
    (hsame : ∀ x : FourLayerVertex G' k, x ≠ .seed → isFree₁ x = isFree₂ x) :
    expectedRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)) (fourLayerGraph G' k) {.seed}
        (NonAdaptiveStrategy.toAdaptive (twoCouponStrategy p hp0 hp1 isFree₁)) =
      expectedRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)) (fourLayerGraph G' k) {.seed}
        (NonAdaptiveStrategy.toAdaptive (twoCouponStrategy p hp0 hp1 isFree₂)) := by
  let M : BuyerModel.{u} := icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)
  let G := fourLayerGraph G' k
  have hact_eq : ∀ ω x,
      LiveReachable G {.seed} (twoCouponStrategy p hp0 hp1 isFree₁) ω x ↔
        LiveReachable G {.seed} (twoCouponStrategy p hp0 hp1 isFree₂) ω x := fun ω x ↦ by
    constructor
    · intro h
      induction h with
      | seed hs => exact .seed hs
      | @step a b _ hab hlive ih =>
        by_cases hb : b = .seed
        · subst hb; exact .seed (Finset.mem_singleton_self FourLayerVertex.seed)
        · refine .step ih hab ?_
          simpa [twoCouponStrategy_apply, hsame b hb] using hlive
    · intro h
      induction h with
      | seed hs => exact .seed hs
      | @step a b _ hab hlive ih =>
        by_cases hb : b = .seed
        · subst hb; exact .seed (Finset.mem_singleton_self FourLayerVertex.seed)
        · refine .step ih hab ?_
          simpa [twoCouponStrategy_apply, hsame b hb] using hlive
  rw [expectedRevenue_eq_sum_expectedVertexRevenue, expectedRevenue_eq_sum_expectedVertexRevenue]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [expectedVertexRevenue_nonAdaptive_eq, expectedVertexRevenue_nonAdaptive_eq]
  split_ifs with hxS
  · rfl
  · have hxne : x ≠ .seed := fun h ↦ hxS (Finset.mem_singleton.mpr h)
    rw [show M.price (twoCouponStrategy p hp0 hp1 isFree₁ x) =
          M.price (twoCouponStrategy p hp0 hp1 isFree₂ x) by
        rw [twoCouponStrategy_apply, twoCouponStrategy_apply, hsame x hxne]]
    congr 2; ext ω
    simp only [Set.mem_ofPred_eq]
    rw [mem_finalActive_icm_iff_liveReachable, mem_finalActive_icm_iff_liveReachable]
    exact hact_eq ω x

/-- **Lemma 7** (`\label{lem:v2}`, `main.tex:1076-1099`): for a `d`-regular graph `G'` (`d ≥ 1`)
with `p = 1 / (4 * d)` and `k = 20 * d`, in any optimal binary two-coupon strategy on
`fourLayerGraph G' k`:
1. every `layer2 e` (`e ∈ V₂`) is offered free and is adjacent to a free vertex in `V₁` (hence
   free-reachable from `seed`), and
2. every `layer3 e j` (`V₃`) is charged full price. -/
theorem fourLayer_opt_v2_free_and_covered {d : ℕ} (hd : 1 ≤ d)
    (hreg : ∀ v : V', G'.degree v = d)
    (isFree : FourLayerVertex G' (20 * d) → Bool)
    (hopt :
      let p : ℝ := 1 / (4 * (d : ℝ))
      have hp0 : 0 < p := by positivity
      have hp1 : p < 1 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        rw [div_lt_one (by positivity)]; linarith
      expectedRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1))
          (fourLayerGraph G' (20 * d)) {.seed}
          (NonAdaptiveStrategy.toAdaptive (twoCouponStrategy p hp0 hp1 isFree)) =
        optNonAdaptiveRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1))
          (fourLayerGraph G' (20 * d)) {.seed}) :
    (∀ e : G'.edgeFinset,
      isFree (.layer2 e) = true ∧ ∃ u : V', u ∈ e.1 ∧ isFree (.layer1 u) = true) ∧
      (∀ (e : G'.edgeFinset) (j : Fin (20 * d)), isFree (.layer3 e j) = false) := by
  classical
  let k := 20 * d
  let p : ℝ := 1 / (4 * (d : ℝ))
  have hdR : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ p < 1 := fourLayer_p_bounds hd
  let M : BuyerModel.{u} := icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)
  let G := fourLayerGraph G' k
  let σ := twoCouponStrategy p hp0 hp1 isFree
  -- Part 1: Every `e ∈ V₂` is free and has a free neighbor in `V₁`.
  have hv2 : ∀ e : G'.edgeFinset,
      isFree (.layer2 e) = true ∧ ∃ u : V', u ∈ e.1 ∧ isFree (.layer1 u) = true := by
    intro e
    by_contra hbad
    have he_edge : e.1 ∈ G'.edgeSet := SimpleGraph.mem_edgeFinset.mp e.2
    obtain ⟨u₁, u₂, hu₁₂_eq⟩ : ∃ u₁ u₂ : V', e.1 = s(u₁, u₂) := by
      induction h : e.1 using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    have hu₁₂_adj : G'.Adj u₁ u₂ := by rwa [hu₁₂_eq] at he_edge
    have hu₁_in : u₁ ∈ e.1 := by rw [hu₁₂_eq]; simp
    have hu₂_in : u₂ ∈ e.1 := by rw [hu₁₂_eq]; simp
    -- Step 1a: Show `Pr[layer2 e ∈ finalActive] < 2 * d * p`.
    have hq_lt : (thresholdMeasure (FourLayerVertex G' k × FourLayerVertex G' k)).real
        {ω | .layer2 e ∈ finalActive M G {.seed} σ.toAdaptive ω} < 2 * (d : ℝ) * p := by
      by_cases he_free : isFree (.layer2 e) = true
      · -- Case 2: `layer2 e` is free, so BOTH `layer1 u₁` and `layer1 u₂` must be full-price.
        have hu₁_full : isFree (.layer1 u₁) = false := by
          cases h : isFree (.layer1 u₁)
          · rfl
          · exact (hbad ⟨he_free, u₁, hu₁_in, h⟩).elim
        have hu₂_full : isFree (.layer1 u₂) = false := by
          cases h : isFree (.layer1 u₂)
          · rfl
          · exact (hbad ⟨he_free, u₂, hu₂_in, h⟩).elim
        let E₁ : Finset (FourLayerVertex G' k × FourLayerVertex G' k) :=
          ((G.neighborFinset (.layer1 u₁)).erase (.layer2 e)).image (fun z ↦ (z, .layer1 u₁))
        let E₂ : Finset (FourLayerVertex G' k × FourLayerVertex G' k) :=
          ((G.neighborFinset (.layer1 u₂)).erase (.layer2 e)).image (fun z ↦ (z, .layer1 u₂))
        let E_in := E₁ ∪ E₂
        have hE₁_card : E₁.card = d := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr
              (show G.Adj (.layer1 u₁) (.layer2 e) from hu₁_in)),
            fourLayer_layer1_neighborFinset_card G' k hreg u₁]
          omega
        have hE₂_card : E₂.card = d := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr
              (show G.Adj (.layer1 u₂) (.layer2 e) from hu₂_in)),
            fourLayer_layer1_neighborFinset_card G' k hreg u₂]
          omega
        have hE_card : E_in.card ≤ 2 * d :=
          (Finset.card_union_le E₁ E₂).trans (by omega)
        have hsub : {ω | .layer2 e ∈ finalActive M G {.seed} σ.toAdaptive ω} ⊆
            {ω | ∃ edge ∈ E_in, ω edge ≤ p} := by
          intro ω hω
          rw [Set.mem_ofPred_eq, mem_finalActive_icm_iff_liveReachable] at hω
          let S : Set (FourLayerVertex G' k) :=
            {x | x = .layer1 u₁ ∨ x = .layer1 u₂ ∨ x = .layer2 e ∨ ∃ j, x = .layer3 e j}
          have hreach : ∀ x, LiveReachable G {.seed} σ ω x → x ∈ S → ∃ edge ∈ E_in, ω edge ≤ p := by
            intro x hx
            induction hx with
            | seed hs =>
              have hs' := Finset.mem_singleton.mp hs; subst hs'
              intro hS; rcases hS with h | h | h | ⟨_, h⟩ <;> cases h
            | @step y x _ hyx hlive ih =>
              intro hxS
              by_cases hyS : y ∈ S
              · exact ih hyS
              · have hy_ne_e : y ≠ .layer2 e := fun h ↦ hyS (Or.inr (Or.inr (Or.inl h)))
                rcases hxS with rfl | rfl | rfl | ⟨j, rfl⟩
                · refine ⟨(y, .layer1 u₁), Finset.mem_union_left E₂ ?_, ?_⟩
                  · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr
                      ⟨hy_ne_e, (SimpleGraph.mem_neighborFinset G _ _).mpr hyx.symm⟩, rfl⟩
                  · dsimp only [σ] at hlive
                    rw [twoCouponStrategy_val, hu₁_full] at hlive
                    exact hlive.resolve_left (ne_of_lt hp1)
                · refine ⟨(y, .layer1 u₂), Finset.mem_union_right E₁ ?_, ?_⟩
                  · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr
                      ⟨hy_ne_e, (SimpleGraph.mem_neighborFinset G _ _).mpr hyx.symm⟩, rfl⟩
                  · dsimp only [σ] at hlive
                    rw [twoCouponStrategy_val, hu₂_full] at hlive
                    exact hlive.resolve_left (ne_of_lt hp1)
                · exfalso
                  cases y with
                  | seed => exact hyx
                  | layer1 v =>
                    have hv : v ∈ s(u₁, u₂) := hu₁₂_eq ▸ hyx
                    rcases Sym2.mem_iff.mp hv with rfl | rfl
                    · exact hyS (Or.inl rfl)
                    · exact hyS (Or.inr (Or.inl rfl))
                  | layer2 _ => exact hyx
                  | layer3 e' j =>
                    have hee' : e = e' := hyx; subst hee'
                    exact hyS (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))
                · exfalso
                  have hy2 : y = .layer2 e := (fourLayer_adj_layer3_iff G' k e j y).mp hyx
                  exact hy_ne_e hy2
          exact hreach (.layer2 e) hω (Or.inr (Or.inr (Or.inl rfl)))
        have hmeas : (thresholdMeasure _).real
              {ω | .layer2 e ∈ finalActive M G {.seed} σ.toAdaptive ω} ≤
            1 - (1 - p) ^ E_in.card := by
          rw [← thresholdMeasure_real_exists_le hp0.le hp1.le E_in]
          exact measureReal_mono hsub
        have hpow_le : 1 - (1 - p) ^ E_in.card ≤ 1 - (1 - p) ^ (2 * d) := by
          have h1 : (1 - p) ^ (2 * d) ≤ (1 - p) ^ E_in.card :=
            pow_le_pow_of_le_one (by linarith) (by linarith) hE_card
          linarith
        have hstrict := one_sub_pow_lt_mul hp0 hp1 (show 2 ≤ 2 * d by omega)
        push_cast at hstrict
        linarith
      · -- Case 1: `layer2 e` is full-price; only the 2 edges from `layer1 u₁, u₂` can activate it.
        have he_full : isFree (.layer2 e) = false := Bool.eq_false_iff.mpr he_free
        let E_in : Finset (FourLayerVertex G' k × FourLayerVertex G' k) :=
          {(.layer1 u₁, .layer2 e), (.layer1 u₂, .layer2 e)}
        have hsub : {ω | .layer2 e ∈ finalActive M G {.seed} σ.toAdaptive ω} ⊆
            {ω | ∃ edge ∈ E_in, ω edge ≤ p} := by
          intro ω hω
          rw [Set.mem_ofPred_eq, mem_finalActive_icm_iff_liveReachable] at hω
          let S : Set (FourLayerVertex G' k) := {x | x = .layer2 e ∨ ∃ j, x = .layer3 e j}
          have hreach : ∀ x, LiveReachable G {.seed} σ ω x → x ∈ S → ∃ edge ∈ E_in, ω edge ≤ p := by
            intro x hx
            induction hx with
            | seed hs =>
              have hs' := Finset.mem_singleton.mp hs; subst hs'
              intro hS; rcases hS with h | ⟨_, h⟩ <;> cases h
            | @step y x _ hyx hlive ih =>
              intro hxS
              by_cases hyS : y ∈ S
              · exact ih hyS
              · rcases hxS with rfl | ⟨j, rfl⟩
                · cases y with
                  | seed => exact hyx.elim
                  | layer1 v =>
                    have hv : v ∈ s(u₁, u₂) := hu₁₂_eq ▸ hyx
                    have hle : ω (.layer1 v, .layer2 e) ≤ p := by
                      dsimp only [σ] at hlive
                      rw [twoCouponStrategy_val, he_full] at hlive
                      exact hlive.resolve_left (ne_of_lt hp1)
                    rcases Sym2.mem_iff.mp hv with rfl | rfl
                    · exact ⟨(.layer1 v, .layer2 e), by simp [E_in], hle⟩
                    · exact ⟨(.layer1 v, .layer2 e), by simp [E_in], hle⟩
                  | layer2 _ => exact hyx.elim
                  | layer3 e' j =>
                    have hee' : e = e' := hyx; subst hee'
                    exact (hyS (Or.inr ⟨j, rfl⟩)).elim
                · have hy2 : y = .layer2 e := (fourLayer_adj_layer3_iff G' k e j y).mp hyx
                  exact (hyS (Or.inl hy2)).elim
          exact hreach (.layer2 e) hω (Or.inl rfl)
        have hmeas : (thresholdMeasure _).real
              {ω | .layer2 e ∈ finalActive M G {.seed} σ.toAdaptive ω} ≤
            1 - (1 - p) ^ E_in.card := by
          rw [← thresholdMeasure_real_exists_le hp0.le hp1.le E_in]
          exact measureReal_mono hsub
        have hE2 : E_in.card ≤ 2 := Finset.card_le_two
        have hpow_le : 1 - (1 - p) ^ E_in.card ≤ 1 - (1 - p) ^ 2 := by
          have := pow_le_pow_of_le_one (a := 1 - p) (by linarith) (by linarith) hE2
          linarith
        have hstrict := one_sub_pow_lt_mul hp0 hp1 (le_rfl : 2 ≤ 2)
        have h2p_le : (2 : ℝ) * p ≤ 2 * (d : ℝ) * p := by nlinarith
        push_cast at hstrict
        linarith
    -- Step 1b: Define improved strategy `isFree'` making `u₁, e` free and all `W_e` full-price.
    let W_e : Finset (FourLayerVertex G' k) := Finset.univ.image (.layer3 e)
    let block : Finset (FourLayerVertex G' k) := insert (.layer1 u₁) (insert (.layer2 e) W_e)
    let isFree' : FourLayerVertex G' k → Bool := fun x ↦
      if x = .layer1 u₁ ∨ x = .layer2 e then true
      else if x ∈ W_e then false
      else isFree x
    let σ' := twoCouponStrategy p hp0 hp1 isFree'
    have hu₁_free' : isFree' (.layer1 u₁) = true := by simp [isFree']
    have he_free' : isFree' (.layer2 e) = true := by simp [isFree']
    have hW_full' : ∀ j : Fin k, isFree' (.layer3 e j) = false := fun j ↦ by
      have hm : FourLayerVertex.layer3 e j ∈ W_e :=
        Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      simp [isFree', hm]
    have he_reach' : ∀ ω, LiveReachable G {.seed} σ' ω (.layer2 e) := fun ω ↦ by
      have h1 : LiveReachable G {.seed} σ' ω (.layer1 u₁) :=
        .step (.seed (Finset.mem_singleton_self FourLayerVertex.seed))
          (show G.Adj .seed (.layer1 u₁) from trivial) (Or.inl (by
            dsimp only [σ']; rw [twoCouponStrategy_val, hu₁_free']; rfl))
      exact .step h1 hu₁_in (Or.inl (by
        dsimp only [σ']; rw [twoCouponStrategy_val, he_free']; rfl))
    -- Outside `block`, `isFree' x = isFree x` and `finalActive σ ω ⊆ finalActive σ' ω`.
    have hmono_out : ∀ ω x, x ∉ block →
        x ∈ finalActive M G {.seed} σ.toAdaptive ω →
        x ∈ finalActive M G {.seed} σ'.toAdaptive ω := by
      intro ω x hx hact
      rw [mem_finalActive_icm_iff_liveReachable] at hact ⊢
      have hall : ∀ y, LiveReachable G {.seed} σ ω y →
          y ∉ W_e → LiveReachable G {.seed} σ' ω y := by
        intro y hy
        induction hy with
        | seed hs => intro _; exact .seed hs
        | @step a b _ hab hlive ih =>
          intro hbW
          by_cases hb_u1e : b = .layer1 u₁ ∨ b = .layer2 e
          · rcases hb_u1e with rfl | rfl
            · exact .step (.seed (Finset.mem_singleton_self FourLayerVertex.seed))
                (show G.Adj .seed (.layer1 u₁) from trivial) (Or.inl (by
                  dsimp only [σ']; rw [twoCouponStrategy_val, hu₁_free']; rfl))
            · exact he_reach' ω
          · by_cases haW : a ∈ W_e
            · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp haW
              have hb2 : b = .layer2 e := (fourLayer_adj_layer3_iff G' k e j b).mp hab.symm
              exact hb2 ▸ he_reach' ω
            · refine .step (ih haW) hab ?_
              have hsame : isFree' b = isFree b := by simp [isFree', hb_u1e, hbW]
              simpa [σ, σ', twoCouponStrategy_apply, hsame] using hlive
      exact hall x hact fun hm ↦ hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    have hrev_out : ∀ x ∉ block,
        expectedVertexRevenue M G {.seed} σ.toAdaptive x ≤
          expectedVertexRevenue M G {.seed} σ'.toAdaptive x := by
      intro x hx
      have hsame : isFree' x = isFree x := by
        have h1 : x ≠ .layer1 u₁ := fun h ↦ hx (h ▸ Finset.mem_insert_self _ _)
        have h2 : x ≠ .layer2 e := fun h ↦
          hx (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
        have h3 : x ∉ W_e := fun h ↦
          hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
        simp [isFree', h1, h2, h3]
      rw [expectedVertexRevenue_nonAdaptive_eq, expectedVertexRevenue_nonAdaptive_eq]
      split_ifs
      · exact le_rfl
      · have hp_eq : M.price (σ x) = M.price (σ' x) := by
          simp [σ, σ', twoCouponStrategy_apply, hsame]
        rw [hp_eq]
        exact mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω ↦ hmono_out ω x hx hω))
          (M.price_nonneg _)
    -- On `block`, `σ` gets `< 4.5` while `σ'` gets `≥ 5`.
    have hrev_block_old :
        ∑ x ∈ block, expectedVertexRevenue M G {.seed} σ.toAdaptive x < 9 / 2 := by
      have hW_bound : ∑ x ∈ W_e, expectedVertexRevenue M G {.seed} σ.toAdaptive x ≤
          (k : ℝ) * p * (thresholdMeasure _).real
            {ω | .layer2 e ∈ finalActive M G {.seed} σ.toAdaptive ω} := by
        rw [show W_e = Finset.univ.image (.layer3 e) from rfl,
          Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
        have hper : ∀ j : Fin k, expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer3 e j) ≤
            p * (thresholdMeasure _).real
              {ω | .layer2 e ∈ finalActive M G {.seed} σ.toAdaptive ω} := fun j ↦ by
          rw [expectedVertexRevenue_nonAdaptive_eq]
          simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte]
          rw [show M.price (σ (.layer3 e j)) =
              (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)).price
                (twoCouponAction p hp0 hp1 (isFree (.layer3 e j))) from rfl, twoCouponAction_price]
          cases hfj : isFree (.layer3 e j)
          · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
            exact (fourLayer_layer3_prob_eq G' k hp0 hp1 isFree e j hfj).le
          · simp only [↓reduceIte, zero_mul]
            exact mul_nonneg hp0.le measureReal_nonneg
        calc ∑ j : Fin k, expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer3 e j)
            ≤ ∑ _j : Fin k, p * (thresholdMeasure _).real
                {ω | .layer2 e ∈ finalActive M G {.seed} σ.toAdaptive ω} :=
              Finset.sum_le_sum fun j _ ↦ hper j
          _ = (k : ℝ) * p * (thresholdMeasure _).real
                {ω | .layer2 e ∈ finalActive M G {.seed} σ.toAdaptive ω} := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hu1_not : FourLayerVertex.layer1 u₁ ∉ insert (.layer2 e) W_e := by
        simp [W_e]
      have he_not : FourLayerVertex.layer2 e ∉ W_e := by simp [W_e]
      rw [show block = insert (.layer1 u₁) (insert (.layer2 e) W_e) from rfl,
        Finset.sum_insert hu1_not, Finset.sum_insert he_not]
      have h1 := expectedVertexRevenue_le_one M G {.seed} σ.toAdaptive (.layer1 u₁)
      have h2 := expectedVertexRevenue_le_one M G {.seed} σ.toAdaptive (.layer2 e)
      have hkp : (k : ℝ) * p = 5 := by
        dsimp only [k, p]; push_cast; field_simp; ring
      have h2dp : 2 * (d : ℝ) * p = 1 / 2 := by
        dsimp only [p]; field_simp; ring
      have hkp_pos : (0 : ℝ) < (k : ℝ) * p := by linarith
      nlinarith
    have hrev_block_new : (5 : ℝ) ≤
        ∑ x ∈ block, expectedVertexRevenue M G {.seed} σ'.toAdaptive x := by
      have hW_sub : W_e ⊆ block := fun x hx ↦
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
      have hW_sum : ∑ x ∈ W_e, expectedVertexRevenue M G {.seed} σ'.toAdaptive x = 5 := by
        rw [show W_e = Finset.univ.image (.layer3 e) from rfl,
          Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
        have hper : ∀ j : Fin k,
            expectedVertexRevenue M G {.seed} σ'.toAdaptive (.layer3 e j) = p := fun j ↦ by
          rw [expectedVertexRevenue_nonAdaptive_eq]
          simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte]
          rw [show M.price (σ' (.layer3 e j)) =
              (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)).price
                (twoCouponAction p hp0 hp1 (isFree' (.layer3 e j))) from rfl,
            twoCouponAction_price, hW_full' j]
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          rw [fourLayer_layer3_prob_eq G' k hp0 hp1 isFree' e j (hW_full' j)]
          have huniv : {ω | FourLayerVertex.layer2 e ∈ finalActive M G {.seed} σ'.toAdaptive ω} =
              Set.univ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            rw [mem_finalActive_icm_iff_liveReachable]
            exact he_reach' ω
          rw [huniv]; simp [Measure.real]
        simp_rw [hper]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [k, p]; push_cast; field_simp; ring
      rw [← hW_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hW_sub fun x _ _ ↦
        expectedVertexRevenue_nonneg M G {.seed} σ'.toAdaptive x
    -- Combine to get `expectedRevenue σ < expectedRevenue σ'`, contradicting `hopt`.
    have hlt : expectedRevenue M G {.seed} σ.toAdaptive <
        expectedRevenue M G {.seed} σ'.toAdaptive := by
      rw [expectedRevenue_eq_sum_expectedVertexRevenue,
        expectedRevenue_eq_sum_expectedVertexRevenue]
      have hsplit : ∀ f : FourLayerVertex G' k → ℝ,
          ∑ x : FourLayerVertex G' k, f x = (∑ x ∈ block, f x) + (∑ x ∈ Finset.univ \ block, f x) :=
        fun f ↦ by
          rw [← Finset.sum_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.subset_univ block)]
      rw [hsplit, hsplit]
      have hout_sum : ∑ x ∈ Finset.univ \ block, expectedVertexRevenue M G {.seed} σ.toAdaptive x ≤
          ∑ x ∈ Finset.univ \ block, expectedVertexRevenue M G {.seed} σ'.toAdaptive x :=
        Finset.sum_le_sum fun x hx ↦ hrev_out x (Finset.mem_sdiff.mp hx).2
      linarith
    have hle_opt := expectedRevenue_le_optNonAdaptiveRevenue M G {.seed} σ'
    linarith
  -- Part 2: Every `layer3 e j` is charged full price (`isFree = false`).
  refine ⟨hv2, fun e j ↦ ?_⟩
  by_contra hnot_false
  have htrue : isFree (.layer3 e j) = true := Bool.eq_true_of_not_eq_false hnot_false
  let isFree' : FourLayerVertex G' k → Bool := fun x ↦
    if x = .layer3 e j then false else isFree x
  let σ' := twoCouponStrategy p hp0 hp1 isFree'
  have he_reach' : ∀ ω, LiveReachable G {.seed} σ' ω (.layer2 e) := fun ω ↦ by
    obtain ⟨he_f, u, hue, hu_f⟩ := hv2 e
    have h1 : LiveReachable G {.seed} σ' ω (.layer1 u) :=
      .step (.seed (Finset.mem_singleton_self FourLayerVertex.seed))
        (show G.Adj .seed (.layer1 u) from trivial) (Or.inl (by
          dsimp only [σ']; rw [twoCouponStrategy_val]
          simp [isFree', hu_f]))
    exact .step h1 hue (Or.inl (by
      dsimp only [σ']; rw [twoCouponStrategy_val]
      simp [isFree', he_f]))
  have hmono : ∀ ω x, x ≠ .layer3 e j →
      x ∈ finalActive M G {.seed} σ.toAdaptive ω →
      x ∈ finalActive M G {.seed} σ'.toAdaptive ω := by
    intro ω x hne hact
    rw [mem_finalActive_icm_iff_liveReachable] at hact ⊢
    have hall : ∀ y, LiveReachable G {.seed} σ ω y →
        y ≠ .layer3 e j → LiveReachable G {.seed} σ' ω y := by
      intro y hy
      induction hy with
      | seed hs => intro _; exact .seed hs
      | @step a b _ hab hlive ih =>
        intro hb
        by_cases ha : a = .layer3 e j
        · subst ha
          have hb2 : b = .layer2 e := (fourLayer_adj_layer3_iff G' k e j b).mp hab.symm
          exact hb2 ▸ he_reach' ω
        · refine .step (ih ha) hab ?_
          have hsame : isFree' b = isFree b := by simp [isFree', hb]
          simpa [σ, σ', twoCouponStrategy_apply, hsame] using hlive
    exact hall x hact hne
  have hrev_other : ∀ x ≠ .layer3 e j,
      expectedVertexRevenue M G {.seed} σ.toAdaptive x ≤
        expectedVertexRevenue M G {.seed} σ'.toAdaptive x := by
    intro x hne
    rw [expectedVertexRevenue_nonAdaptive_eq, expectedVertexRevenue_nonAdaptive_eq]
    split_ifs
    · exact le_rfl
    · have hsame : isFree' x = isFree x := by simp [isFree', hne]
      rw [show M.price (σ x) = M.price (σ' x) by simp [σ, σ', twoCouponStrategy_apply, hsame]]
      exact mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω ↦ hmono ω x hne hω))
        (M.price_nonneg _)
  have hrev_old_ej : expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer3 e j) = 0 := by
    rw [expectedVertexRevenue_nonAdaptive_eq]
    simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte]
    rw [show M.price (σ (.layer3 e j)) =
        (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)).price
          (twoCouponAction p hp0 hp1 (isFree (.layer3 e j))) from rfl,
      twoCouponAction_price, htrue]
    simp
  have hrev_new_ej : expectedVertexRevenue M G {.seed} σ'.toAdaptive (.layer3 e j) = p := by
    rw [expectedVertexRevenue_nonAdaptive_eq]
    simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte]
    rw [show M.price (σ' (.layer3 e j)) =
        (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)).price
          (twoCouponAction p hp0 hp1 (isFree' (.layer3 e j))) from rfl,
      twoCouponAction_price, show isFree' (.layer3 e j) = false by simp [isFree']]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [fourLayer_layer3_prob_eq G' k hp0 hp1 isFree' e j (by simp [isFree'])]
    have huniv : {ω | FourLayerVertex.layer2 e ∈ finalActive M G {.seed} σ'.toAdaptive ω} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [mem_finalActive_icm_iff_liveReachable]
      exact he_reach' ω
    rw [huniv]; simp [Measure.real]
  have hlt : expectedRevenue M G {.seed} σ.toAdaptive <
      expectedRevenue M G {.seed} σ'.toAdaptive := by
    rw [expectedRevenue_eq_sum_expectedVertexRevenue, expectedRevenue_eq_sum_expectedVertexRevenue]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.layer3 e j)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (.layer3 e j)), hrev_old_ej, hrev_new_ej]
    have hrest :
        ∑ x ∈ Finset.univ.erase (.layer3 e j),
            expectedVertexRevenue M G {.seed} σ.toAdaptive x ≤
          ∑ x ∈ Finset.univ.erase (.layer3 e j),
            expectedVertexRevenue M G {.seed} σ'.toAdaptive x :=
      Finset.sum_le_sum fun x hx ↦ hrev_other x (Finset.mem_erase.mp hx).1
    linarith
  have hle_opt := expectedRevenue_le_optNonAdaptiveRevenue M G {.seed} σ'
  linarith

/-! ### Lemma 8: Exact Revenue Formula and Minimum Vertex Cover Correspondence -/

/-- Strategy on `fourLayerGraph G' k` determined by a subset `C ⊆ V'` of free vertices in `V₁`,
with all of `V₂` free and all of `V₃` full-price. -/
@[expose] def vertexCoverBoolStrategy (C : Finset V') : FourLayerVertex G' k → Bool
  | .seed => true
  | .layer1 v => decide (v ∈ C)
  | .layer2 _ => true
  | .layer3 _ _ => false

/-- Exact expected revenue formula for a general (not necessarily regular) graph `G'` when `C ⊆ V'`
is a vertex cover, `V₂` is free, and `V₃` is full-price:
`∑ u ∈ univ \ C, (1 - (1 - p)^(G'.degree u + 1)) + p * k * |E(G')|`. -/
theorem fourLayer_expectedRevenue_of_vertexCover_general {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (C : Finset V') (hC : IsVertexCover G' C) :
    expectedRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)) (fourLayerGraph G' k) {.seed}
        (NonAdaptiveStrategy.toAdaptive
          (twoCouponStrategy p hp0 hp1 (vertexCoverBoolStrategy G' k C))) =
      (∑ u ∈ Finset.univ \ C, (1 - (1 - p) ^ (G'.degree u + 1))) +
        p * ((k * G'.edgeFinset.card : ℕ) : ℝ) := by
  classical
  let M : BuyerModel.{u} := icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)
  let G := fourLayerGraph G' k
  let isFree := vertexCoverBoolStrategy G' k C
  let σ := twoCouponStrategy p hp0 hp1 isFree
  have hC_reach : ∀ ω (u : V'), u ∈ C → LiveReachable G {.seed} σ ω (.layer1 u) := fun ω u hu ↦
    .step (.seed (Finset.mem_singleton_self FourLayerVertex.seed))
      (show G.Adj .seed (.layer1 u) from trivial) (Or.inl (by
        dsimp only [σ]
        rw [twoCouponStrategy_val]; simp [isFree, vertexCoverBoolStrategy, hu]))
  have hv2_reach : ∀ ω (e : G'.edgeFinset), LiveReachable G {.seed} σ ω (.layer2 e) := fun ω e ↦ by
    obtain ⟨u, huC, hue⟩ := (isVertexCover_iff_edgeFinset.mp hC) e
    exact .step (hC_reach ω u huC) hue (Or.inl (by
      dsimp only [σ]
      rw [twoCouponStrategy_val]; simp [isFree, vertexCoverBoolStrategy]))
  -- Compute expected vertex revenue on each of the four layers.
  have hrev_seed : expectedVertexRevenue M G {.seed} σ.toAdaptive .seed = 0 := by
    rw [expectedVertexRevenue_nonAdaptive_eq]; simp only [Finset.mem_singleton, ↓reduceIte]
  have hrev_v2 : ∀ e : G'.edgeFinset,
      expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer2 e) = 0 := fun e ↦ by
    rw [expectedVertexRevenue_nonAdaptive_eq]
    simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte]
    rw [show M.price (σ (.layer2 e)) =
        (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)).price
          (twoCouponAction p hp0 hp1 true) from rfl, twoCouponAction_price]
    simp
  have hrev_v3 : ∀ (e : G'.edgeFinset) (j : Fin k),
      expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer3 e j) = p := fun e j ↦ by
    rw [expectedVertexRevenue_nonAdaptive_eq]
    simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte]
    rw [show M.price (σ (.layer3 e j)) =
        (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)).price
          (twoCouponAction p hp0 hp1 false) from rfl, twoCouponAction_price]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [fourLayer_layer3_prob_eq G' k hp0 hp1 isFree e j rfl]
    have huniv : {ω | FourLayerVertex.layer2 e ∈ finalActive M G {.seed} σ.toAdaptive ω} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [mem_finalActive_icm_iff_liveReachable]
      exact hv2_reach ω e
    rw [huniv]; simp [Measure.real]
  have hrev_v1_in : ∀ u ∈ C,
      expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer1 u) = 0 := fun u hu ↦ by
    rw [expectedVertexRevenue_nonAdaptive_eq]
    simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte]
    rw [show M.price (σ (.layer1 u)) =
        (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)).price
          (twoCouponAction p hp0 hp1 (decide (u ∈ C))) from rfl, twoCouponAction_price]
    simp [hu]
  have hrev_v1_out : ∀ u ∉ C,
      expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer1 u) =
        1 - (1 - p) ^ (G'.degree u + 1) := fun u hu ↦ by
    rw [expectedVertexRevenue_nonAdaptive_eq]
    simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte]
    have hfull : isFree (.layer1 u) = false := by simp [isFree, vertexCoverBoolStrategy, hu]
    rw [show M.price (σ (.layer1 u)) =
        (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)).price
          (twoCouponAction p hp0 hp1 (isFree (.layer1 u))) from rfl, twoCouponAction_price, hfull]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    let E_u : Finset (FourLayerVertex G' k × FourLayerVertex G' k) :=
      (G.neighborFinset (.layer1 u)).image (fun z ↦ (z, .layer1 u))
    have hset : {ω | FourLayerVertex.layer1 u ∈ finalActive M G {.seed} σ.toAdaptive ω} =
        {ω | ∃ edge ∈ E_u, ω edge ≤ p} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [mem_finalActive_icm_iff_liveReachable]
      constructor
      · intro h
        cases h with
        | seed hs => exact absurd (Finset.mem_singleton.mp hs) (by simp)
        | @step z _ _ hzu hlive =>
          refine ⟨(z, .layer1 u), Finset.mem_image.mpr
            ⟨z, (SimpleGraph.mem_neighborFinset G _ _).mpr hzu.symm, rfl⟩, ?_⟩
          dsimp only [σ] at hlive
          rw [twoCouponStrategy_val, hfull] at hlive
          exact hlive.resolve_left (ne_of_lt hp1)
      · rintro ⟨edge, hedge, hle⟩
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hedge
        have hzu : G.Adj z (.layer1 u) := ((SimpleGraph.mem_neighborFinset G _ _).mp hz).symm
        have hz_reach : LiveReachable G {.seed} σ ω z := by
          cases z with
          | seed => exact .seed (Finset.mem_singleton_self FourLayerVertex.seed)
          | layer1 _ => exact hzu.elim
          | layer2 e => exact hv2_reach ω e
          | layer3 _ _ => exact hzu.elim
        refine .step hz_reach hzu (Or.inr ?_)
        dsimp only [σ]; rw [twoCouponStrategy_val, hfull]; exact hle
    have hcard_Eu : E_u.card = G'.degree u + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
      -- Count neighbors of `layer1 u` (`seed` plus incident edges of `G'`).
      have hnb : G.neighborFinset (.layer1 u) =
          insert .seed ((Finset.univ.filter fun e : G'.edgeFinset ↦ u ∈ e.1).image .layer2) := by
        ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
        cases x <;> simp [G, fourLayerGraph]
      have hcard_inc : (Finset.univ.filter fun e : G'.edgeFinset ↦ u ∈ e.1).card = G'.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun e he ↦
            (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2).choose) ?_ ?_ ?_
        · intro e he
          have hu' : u ∈ e.1 := (Finset.mem_filter.mp he).2
          have hspec : s(u, (Sym2.mem_iff_exists.mp hu').choose) = e.1 :=
            (Sym2.mem_iff_exists.mp hu').choose_spec.symm
          have hadj : G'.Adj u (Sym2.mem_iff_exists.mp hu').choose := by
            have := SimpleGraph.mem_edgeFinset.mp e.2; rwa [← hspec] at this
          exact (SimpleGraph.mem_neighborFinset G' u _).mpr hadj
        · intro e₁ he₁ e₂ he₂ heq
          have h1 : s(u, (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₁).2).choose) = e₁.1 :=
            (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₁).2).choose_spec.symm
          have h2 : s(u, (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₂).2).choose) = e₂.1 :=
            (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₂).2).choose_spec.symm
          exact Subtype.ext (h1.symm.trans ((congrArg (fun w ↦ s(u, w)) heq).trans h2))
        · intro w hw
          have huw : G'.Adj u w := (SimpleGraph.mem_neighborFinset G' u w).mp hw
          let e : G'.edgeFinset := ⟨s(u, w), SimpleGraph.mem_edgeFinset.mpr huw⟩
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [e]⟩, ?_⟩
          have hspec := (Sym2.mem_iff_exists.mp (show u ∈ e.1 by simp [e])).choose_spec
          rcases Sym2.eq_iff.mp hspec with ⟨_, h⟩ | ⟨_, h2⟩
          · exact h.symm
          · exact (huw.ne h2.symm).elim
      rw [hnb, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), hcard_inc]
    rw [show M.sampleMeasure (FourLayerVertex G' k) = thresholdMeasure _ from rfl,
      hset, thresholdMeasure_real_exists_le hp0.le hp1.le E_u, hcard_Eu]
  -- Sum over all four layers via `fourLayerVertexEquiv`.
  rw [expectedRevenue_eq_sum_expectedVertexRevenue,
    Fintype.sum_equiv (fourLayerVertexEquiv G' k) _
      (fun y ↦ expectedVertexRevenue M G {.seed} σ.toAdaptive ((fourLayerVertexEquiv G' k).symm y))
      (fun x ↦ by simp [M, G, σ, isFree])]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  change expectedVertexRevenue M G {.seed} σ.toAdaptive .seed +
      ((∑ u : V', expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer1 u)) +
        ((∑ e : G'.edgeFinset, expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer2 e)) +
          ∑ e : G'.edgeFinset, ∑ j : Fin k,
            expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer3 e j))) = _
  rw [hrev_seed, zero_add]
  have hv2_zero : ∑ e : G'.edgeFinset,
      expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer2 e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ hrev_v2 e
  have hv3_sum : ∑ e : G'.edgeFinset, ∑ j : Fin k,
      expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer3 e j) =
      p * ((k * G'.edgeFinset.card : ℕ) : ℝ) := by
    simp_rw [hrev_v3]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hv1_sum : ∑ u : V', expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer1 u) =
      ∑ u ∈ Finset.univ \ C, (1 - (1 - p) ^ (G'.degree u + 1)) := by
    have hpart : ∑ u : V', expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer1 u) =
        (∑ u ∈ C, expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer1 u)) +
        (∑ u ∈ Finset.univ \ C, expectedVertexRevenue M G {.seed} σ.toAdaptive (.layer1 u)) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ C)]
    rw [hpart, Finset.sum_eq_zero hrev_v1_in, zero_add]
    exact Finset.sum_congr rfl fun u hu ↦ hrev_v1_out u (Finset.mem_sdiff.mp hu).2
  rw [hv2_zero, zero_add, hv3_sum, hv1_sum]

/-- Exact expected revenue formula (`main.tex:1130`) specialized to a `d`-regular graph `G'`:
`(|V'| - |C|) * (1 - (1 - p)^(d + 1)) + p * k * |E(G')|`. -/
theorem fourLayer_expectedRevenue_of_vertexCover {d : ℕ} (hreg : ∀ v : V', G'.degree v = d)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (C : Finset V') (hC : IsVertexCover G' C) :
    expectedRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)) (fourLayerGraph G' k) {.seed}
        (NonAdaptiveStrategy.toAdaptive
          (twoCouponStrategy p hp0 hp1 (vertexCoverBoolStrategy G' k C))) =
      ((Fintype.card V' - C.card : ℕ) : ℝ) * (1 - (1 - p) ^ (d + 1)) +
        p * ((k * G'.edgeFinset.card : ℕ) : ℝ) := by
  rw [fourLayer_expectedRevenue_of_vertexCover_general G' k hp0 hp1 C hC]
  congr 1
  have hsum : ∑ u ∈ Finset.univ \ C, (1 - (1 - p) ^ (G'.degree u + 1)) =
      ((Finset.univ \ C).card : ℝ) * (1 - (1 - p) ^ (d + 1)) := by
    rw [Finset.sum_congr rfl (fun u _ ↦ by rw [hreg u]), Finset.sum_const, nsmul_eq_mul]
  rw [hsum, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]

/-- **Lemma 8** (`\label{lem:v1}`, `main.tex:1108-1132`): for a `d`-regular graph `G'` (`d ≥ 1`)
with `p = 1 / (4 * d)` and `k = 20 * d`, the set `C` of free `V₁`-vertices chosen by any optimal
two-coupon binary strategy is a minimum vertex cover of `G'`. -/
theorem fourLayer_opt_isMinVertexCover {d : ℕ} (hd : 1 ≤ d)
    (hreg : ∀ v : V', G'.degree v = d)
    (isFree : FourLayerVertex G' (20 * d) → Bool)
    (hopt :
      let p : ℝ := 1 / (4 * (d : ℝ))
      have hp0 : 0 < p := by positivity
      have hp1 : p < 1 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        rw [div_lt_one (by positivity)]; linarith
      expectedRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1))
          (fourLayerGraph G' (20 * d)) {.seed}
          (NonAdaptiveStrategy.toAdaptive (twoCouponStrategy p hp0 hp1 isFree)) =
        optNonAdaptiveRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1))
          (fourLayerGraph G' (20 * d)) {.seed}) :
    let C : Finset V' := Finset.univ.filter fun u ↦ isFree (.layer1 u) = true
    IsVertexCover G' C ∧ C.card = minVertexCoverCard G' := by
  classical
  let k := 20 * d
  let p : ℝ := 1 / (4 * (d : ℝ))
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ p < 1 := fourLayer_p_bounds hd
  let M : BuyerModel.{u} := icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)
  let G := fourLayerGraph G' k
  obtain ⟨hv2, hv3⟩ := fourLayer_opt_v2_free_and_covered G' hd hreg isFree hopt
  let C : Finset V' := Finset.univ.filter fun u ↦ isFree (.layer1 u) = true
  have hC_vc : IsVertexCover G' C := isVertexCover_iff_edgeFinset.mpr fun e ↦ by
    obtain ⟨_, u, hue, huf⟩ := hv2 e
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huf⟩, hue⟩
  have hrev_eq_vc : expectedRevenue M G {.seed}
        (NonAdaptiveStrategy.toAdaptive (twoCouponStrategy p hp0 hp1 isFree)) =
      expectedRevenue M G {.seed}
        (NonAdaptiveStrategy.toAdaptive
          (twoCouponStrategy p hp0 hp1 (vertexCoverBoolStrategy G' k C))) :=
    expectedRevenue_twoCouponStrategy_congr_nonSeed G' k hp0 hp1 isFree _ fun x hx ↦ by
      cases x with
      | seed => exact (hx rfl).elim
      | layer1 u => simp [C, vertexCoverBoolStrategy]
      | layer2 e => simp [vertexCoverBoolStrategy, (hv2 e).1]
      | layer3 e j => simp [vertexCoverBoolStrategy, hv3 e j]
  -- Compare `C` against a minimum vertex cover `C*`.
  obtain ⟨Cstar, hCstar_vc, hCstar_card⟩ := exists_minVertexCover G'
  have hge_Cstar : expectedRevenue M G {.seed}
        (NonAdaptiveStrategy.toAdaptive
          (twoCouponStrategy p hp0 hp1 (vertexCoverBoolStrategy G' k Cstar))) ≤
      expectedRevenue M G {.seed}
        (NonAdaptiveStrategy.toAdaptive
          (twoCouponStrategy p hp0 hp1 (vertexCoverBoolStrategy G' k C))) := by
    rw [← hrev_eq_vc, hopt]
    exact expectedRevenue_le_optNonAdaptiveRevenue M G {.seed} _
  rw [fourLayer_expectedRevenue_of_vertexCover G' k hreg hp0 hp1 Cstar hCstar_vc,
    fourLayer_expectedRevenue_of_vertexCover G' k hreg hp0 hp1 C hC_vc] at hge_Cstar
  have hcoeff_pos : 0 < 1 - (1 - p) ^ (d + 1) := by
    have hlt : (1 - p) ^ (d + 1) < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (Nat.succ_ne_zero d)
    linarith
  have hcard_le : (Fintype.card V' - Cstar.card : ℕ) ≤ Fintype.card V' - C.card := by
    have hR : ((Fintype.card V' - Cstar.card : ℕ) : ℝ) ≤ ((Fintype.card V' - C.card : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast hR
  have hC_le_V : C.card ≤ Fintype.card V' := Finset.card_le_univ C
  have hCstar_le_V : Cstar.card ≤ Fintype.card V' := Finset.card_le_univ Cstar
  have hmin_le : minVertexCoverCard G' ≤ C.card := minVertexCoverCard_le hC_vc
  change IsVertexCover G' C ∧ C.card = minVertexCoverCard G'
  refine ⟨hC_vc, by omega⟩

/-- Exact optimal non-adaptive revenue of `fourLayerGraph G' (20 * d)` for a `d`-regular graph `G'`
(`d ≥ 1`, `p = 1 / (4 * d)`):
`(|V'| - τ(G')) * (1 - (1 - 1 / (4 * d))^(d + 1)) + 5 * |E(G')|`. -/
theorem fourLayer_optNonAdaptiveRevenue_eq {d : ℕ} (hd : 1 ≤ d)
    (hreg : ∀ v : V', G'.degree v = d) :
    let p : ℝ := 1 / (4 * (d : ℝ))
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      rw [div_lt_one (by positivity)]; linarith
    optNonAdaptiveRevenue (icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1))
        (fourLayerGraph G' (20 * d)) {.seed} =
      ((Fintype.card V' - minVertexCoverCard G' : ℕ) : ℝ) * (1 - (1 - p) ^ (d + 1)) +
        5 * (G'.edgeFinset.card : ℝ) := by
  classical
  let k := 20 * d
  let p : ℝ := 1 / (4 * (d : ℝ))
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ p < 1 := fourLayer_p_bounds hd
  let M : BuyerModel.{u} := icmBuyerModel.{u} (twoCouponCostFn p hp0 hp1)
  let G := fourLayerGraph G' k
  obtain ⟨isFree, hopt⟩ := exists_opt_twoCouponStrategy G {.seed} p hp0 hp1
  obtain ⟨hv2, hv3⟩ := fourLayer_opt_v2_free_and_covered G' hd hreg isFree hopt
  obtain ⟨hC_vc, hC_min⟩ := fourLayer_opt_isMinVertexCover G' hd hreg isFree hopt
  let C : Finset V' := Finset.univ.filter fun u ↦ isFree (.layer1 u) = true
  have hrev_eq : expectedRevenue M G {.seed}
        (NonAdaptiveStrategy.toAdaptive (twoCouponStrategy p hp0 hp1 isFree)) =
      expectedRevenue M G {.seed}
        (NonAdaptiveStrategy.toAdaptive
          (twoCouponStrategy p hp0 hp1 (vertexCoverBoolStrategy G' k C))) :=
    expectedRevenue_twoCouponStrategy_congr_nonSeed G' k hp0 hp1 isFree _ fun x hx ↦ by
      cases x with
      | seed => exact (hx rfl).elim
      | layer1 u => simp [C, vertexCoverBoolStrategy]
      | layer2 e => simp [vertexCoverBoolStrategy, (hv2 e).1]
      | layer3 e j => simp [vertexCoverBoolStrategy, hv3 e j]
  dsimp only
  rw [← hopt, hrev_eq, fourLayer_expectedRevenue_of_vertexCover G' k hreg hp0 hp1 C hC_vc, hC_min]
  congr 1
  dsimp only [k, p]
  push_cast
  field_simp
  ring

end FourLayerAnalysis

/-! ### Source Discrepancy Witness: Lemma 8 Fails for Non-Regular Bounded-Degree Graphs -/

/-- Explicit 11-vertex graph of maximum degree `4` (`0` adjacent to `1, 2, 3, 4`; `3` adjacent to
`5, 6, 7`; `4` adjacent to `8, 9, 10`) demonstrating that Lemma 8 (`main.tex:1108-1132`) fails
without the `d`-regularity assumption (`main.tex:1042, 1126-1128`). -/
@[expose] def nonRegularCounterexampleGraph : SimpleGraph (Fin 11) where
  Adj u v :=
    ((u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) ||
     (v == 0 && (u == 1 || u == 2 || u == 3 || u == 4)) ||
     (u == 3 && (v == 5 || v == 6 || v == 7)) ||
     (v == 3 && (u == 5 || u == 6 || u == 7)) ||
     (u == 4 && (v == 8 || v == 9 || v == 10)) ||
     (v == 4 && (u == 8 || u == 9 || u == 10))) = true
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

instance instDecidableRelNonRegularCounterexample :
    DecidableRel nonRegularCounterexampleGraph.Adj :=
  fun u v ↦ by dsimp only [nonRegularCounterexampleGraph]; infer_instance

/-- Witness showing Lemma 8 (`main.tex:1108-1132`) fails on a non-regular graph of maximum degree
`d = 4` (`p = 1/16`, `k = 80`): the non-minimum vertex cover `C_alt = {1, 2, 3, 4}` (size `4`)
strictly outperforms the unique minimum vertex cover `C_min = {0, 3, 4}` (size `3`), since
`1 - (15/16)^5 = 289201 / 1048576 > 253952 / 1048576 = 2 * (1 - (15/16)^2)`. -/
theorem lemma8_fails_nonregular_bounded_degree :
    let G' := nonRegularCounterexampleGraph
    let p : ℝ := 1 / 16
    have hp0 : 0 < p := by norm_num
    have hp1 : p < 1 := by norm_num
    let C_min : Finset (Fin 11) := {0, 3, 4}
    let C_alt : Finset (Fin 11) := {1, 2, 3, 4}
    (∀ v : Fin 11, G'.degree v ≤ 4) ∧
      IsVertexCover G' C_min ∧ C_min.card = minVertexCoverCard G' ∧
      IsVertexCover G' C_alt ∧ C_min.card < C_alt.card ∧
      expectedRevenue (icmBuyerModel.{0} (twoCouponCostFn p hp0 hp1))
          (fourLayerGraph G' 80) {.seed}
          (NonAdaptiveStrategy.toAdaptive
            (twoCouponStrategy p hp0 hp1 (vertexCoverBoolStrategy G' 80 C_min))) <
        expectedRevenue (icmBuyerModel.{0} (twoCouponCostFn p hp0 hp1))
          (fourLayerGraph G' 80) {.seed}
          (NonAdaptiveStrategy.toAdaptive
            (twoCouponStrategy p hp0 hp1 (vertexCoverBoolStrategy G' 80 C_alt))) := by
  let G' := nonRegularCounterexampleGraph
  let p : ℝ := 1 / 16
  have hp0 : 0 < p := by norm_num
  have hp1 : p < 1 := by norm_num
  let C_min : Finset (Fin 11) := {0, 3, 4}
  let C_alt : Finset (Fin 11) := {1, 2, 3, 4}
  have hdeg : ∀ v : Fin 11, G'.degree v ≤ 4 := by decide
  have hCmin_vc : IsVertexCover G' C_min := by
    intro u v huv; revert u v huv; decide
  have hCalt_vc : IsVertexCover G' C_alt := by
    intro u v huv; revert u v huv; decide
  have hmin3 : minVertexCoverCard G' = 3 := by
    refine le_antisymm (minVertexCoverCard_le hCmin_vc) ?_
    obtain ⟨C, hC, hCeq⟩ := exists_minVertexCover G'
    rw [← hCeq]
    have h01 : (0 : Fin 11) ∈ C ∨ (1 : Fin 11) ∈ C := hC 0 1 (by decide)
    have h35 : (3 : Fin 11) ∈ C ∨ (5 : Fin 11) ∈ C := hC 3 5 (by decide)
    have h48 : (4 : Fin 11) ∈ C ∨ (8 : Fin 11) ∈ C := hC 4 8 (by decide)
    have hsub : 3 ≤ C.card := by
      let a : Fin 11 := if (0 : Fin 11) ∈ C then 0 else 1
      let b : Fin 11 := if (3 : Fin 11) ∈ C then 3 else 5
      let c : Fin 11 := if (4 : Fin 11) ∈ C then 4 else 8
      have ha : a ∈ C := by
        dsimp [a]; split_ifs with h
        · exact h
        · exact h01.resolve_left h
      have hb : b ∈ C := by
        dsimp [b]; split_ifs with h
        · exact h
        · exact h35.resolve_left h
      have hc : c ∈ C := by
        dsimp [c]; split_ifs with h
        · exact h
        · exact h48.resolve_left h
      have hab : a ≠ b := by dsimp [a, b]; split_ifs <;> decide
      have hac : a ≠ c := by dsimp [a, c]; split_ifs <;> decide
      have hbc : b ≠ c := by dsimp [b, c]; split_ifs <;> decide
      have htri : ({a, b, c} : Finset (Fin 11)) ⊆ C := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({a, b, c} : Finset (Fin 11)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      exact hcard3 ▸ Finset.card_le_card htri
    exact hsub
  refine ⟨hdeg, hCmin_vc, by rw [hmin3]; decide, hCalt_vc, by decide, ?_⟩
  rw [fourLayer_expectedRevenue_of_vertexCover_general G' 80 hp0 hp1 C_min hCmin_vc,
    fourLayer_expectedRevenue_of_vertexCover_general G' 80 hp0 hp1 C_alt hCalt_vc]
  have h1 : Finset.univ \ C_min = ({1, 2, 5, 6, 7, 8, 9, 10} : Finset (Fin 11)) := by decide
  have h2 : Finset.univ \ C_alt = ({0, 5, 6, 7, 8, 9, 10} : Finset (Fin 11)) := by decide
  have hd0 : G'.degree 0 = 4 := by decide
  have hd1 : G'.degree 1 = 1 := by decide
  have hd2 : G'.degree 2 = 1 := by decide
  have hd5 : G'.degree 5 = 1 := by decide
  have hd6 : G'.degree 6 = 1 := by decide
  have hd7 : G'.degree 7 = 1 := by decide
  have hd8 : G'.degree 8 = 1 := by decide
  have hd9 : G'.degree 9 = 1 := by decide
  have hd10 : G'.degree 10 = 1 := by decide
  rw [h1, h2]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, hd0, hd1, hd2, hd5, hd6, hd7, hd8, hd9, hd10]
  norm_num [p]

end Papers.arxiv_0902_3485
