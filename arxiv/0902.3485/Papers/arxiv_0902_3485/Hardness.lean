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

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_0902_3485.FourLayerReduction
public import Papers.arxiv_0902_3485.FourRegularize
import CslibFrontier.Computability.Complexity.Problems.IndependentSet.Sparse
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Hardness of Optimal Pricing in the Two-Coupon Independent Cascade Model

This module proves **Theorem 2** (`\label{lem:twocoupon}`, `main.tex:1138-1140`): finding an
optimal non-adaptive pricing strategy in the two-coupon Independent Cascade Model is NP-hard
under polynomial-time many-one reductions (`Cslib.Complexity.NPHard`).

The reduction chain composes:
1. `Cslib.Complexity.ThreeSATThree_npHard` (`3SAT` with clause width `≤ 3` and `≤ 3` occurrences
   per variable);
2. `Cslib.Complexity.SAT.toSparseIndependentSet` (maximum degree `≤ 4` via
   `sparseIndependentSet_deg_le_four`) and `IndependentSet.toVertexCover`;
3. `FourRegularize.fourRegularize` (exact `4`-regularization via two copies + `K_{3,4} + (2,3)`
   gadgets, transforming the vertex cover number as `2 * τ + 4 * M`);
4. the explicit `4`-layer graph `fourLayerCslibGraph` with `d = 4`, `p = 1/16`, `k = 80`, whose
   induced simple graph is isomorphic to `fourLayerGraph H'.induced 80` and whose exact optimal
   non-adaptive revenue is given by `fourLayer_optNonAdaptiveRevenue_eq`.

## Main definitions

* `Papers.arxiv_0902_3485.TwoCouponPricingInstance`: decision-problem instance `(graph, seed,
  pNum, pDen, targetNum, targetDen)` for optimal two-coupon `ICM` pricing.
* `Papers.arxiv_0902_3485.encTwoCouponPricingInstance`: framed binary encoding of
  `TwoCouponPricingInstance`.
* `Papers.arxiv_0902_3485.TwoCouponOptimalStrategy`: decision language of instances whose
  optimal non-adaptive two-coupon `ICM` revenue is at least `targetNum / targetDen`.
* `Papers.arxiv_0902_3485.threeSATThreeToTwoCoupon`: polynomial-time many-one reduction from
  `ThreeSATThree` to `TwoCouponOptimalStrategy`.

## Main results

* `Papers.arxiv_0902_3485.optNonAdaptiveRevenue_icm_eq_of_iso`: graph-isomorphism invariance of
  `optNonAdaptiveRevenue` in `icmBuyerModel`.
* `Papers.arxiv_0902_3485.twoCouponOptimalStrategy_npHard`: **Theorem 2** —
  `TwoCouponOptimalStrategy` is NP-hard under `encTwoCouponPricingInstance`.
* `Papers.arxiv_0902_3485.twoCouponOptimalStrategy_nonempty` and
  `Papers.arxiv_0902_3485.noTwoCouponInstance_notMem`: non-vacuity witnesses (explicit YES
  and NO instances of `TwoCouponOptimalStrategy`).
-/

public section

namespace Papers.arxiv_0902_3485

open MeasureTheory Cslib.Complexity Cslib.Logic.PL Cslib.GameTheory.Network
open Turing.MultiTapeTM ComputableInPolyTime

universe u

/-! ### Graph-Isomorphism Invariance of Optimal Non-Adaptive `ICM` Revenue -/

/-- Non-adaptive expected revenue in `icmBuyerModel` is invariant under graph isomorphisms
mapping the seed set `S₁` to `S₂`. -/
theorem expectedRevenue_icm_eq_of_iso (C : ICMCostFn)
    {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (S₁ : Finset V₁) (S₂ : Finset V₂) (hS : S₂ = S₁.map e.toEquiv.toEmbedding)
    (σ₂ : NonAdaptiveStrategy V₂ (Set.Icc (0 : ℝ) 1)) :
    expectedRevenue (icmBuyerModel.{u} C) G₁ S₁
        (NonAdaptiveStrategy.toAdaptive (fun v ↦ σ₂ (e v))) =
      expectedRevenue (icmBuyerModel.{u} C) G₂ S₂ (NonAdaptiveStrategy.toAdaptive σ₂) := by
  let M : BuyerModel.{u} := icmBuyerModel.{u} C
  let σ₁ : NonAdaptiveStrategy V₁ (Set.Icc (0 : ℝ) 1) := fun v ↦ σ₂ (e v)
  let f : V₁ × V₁ ≃ V₂ × V₂ := Equiv.prodCongr e.toEquiv e.toEquiv
  let eΩ : (V₁ × V₁ → ℝ) ≃ᵐ (V₂ × V₂ → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : V₂ × V₂ ↦ ℝ) f
  have hmp : MeasurePreserving eΩ (thresholdMeasure (V₁ × V₁)) (thresholdMeasure (V₂ × V₂)) := by
    simpa [thresholdMeasure_def, eΩ] using
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : V₂ × V₂ ↦ unitMeasure) f
  have heΩ_apply : ∀ (ω₁ : V₁ × V₁ → ℝ) (a b : V₁), eΩ ω₁ (e a, e b) = ω₁ (a, b) := by
    intro ω₁ a b
    have h1 : eΩ ω₁ (f (a, b)) = ω₁ (a, b) := by
      simp [eΩ, MeasurableEquiv.piCongrLeft]
    simpa [f] using h1
  have hreach_iff : ∀ (ω₁ : V₁ × V₁ → ℝ) (v : V₁),
      LiveReachable G₁ S₁ σ₁ ω₁ v ↔ LiveReachable G₂ S₂ σ₂ (eΩ ω₁) (e v) := by
    intro ω₁ v
    constructor
    · intro h
      induction h with
      | seed hu =>
        exact .seed (hS ▸ Finset.mem_map.mpr ⟨_, hu, rfl⟩)
      | @step a b _ hab hlive ih =>
        refine .step ih (e.map_rel_iff.mpr hab) ?_
        simpa [σ₁, heΩ_apply] using hlive
    · intro h
      have hgen : ∀ w, LiveReachable G₂ S₂ σ₂ (eΩ ω₁) w → LiveReachable G₁ S₁ σ₁ ω₁ (e.symm w) := by
        intro w hw
        induction hw with
        | seed hu =>
          rw [hS] at hu
          obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hu
          simpa using LiveReachable.seed huS
        | @step a b _ hab hlive ih =>
          have hab1 : G₁.Adj (e.symm a) (e.symm b) := e.symm.map_rel_iff.mpr hab
          refine .step ih hab1 ?_
          have hω_eq : eΩ ω₁ (a, b) = ω₁ (e.symm a, e.symm b) := by
            simpa using heΩ_apply ω₁ (e.symm a) (e.symm b)
          simpa [σ₁, hω_eq] using hlive
      simpa using hgen (e v) h
  rw [expectedRevenue_eq_sum_expectedVertexRevenue, expectedRevenue_eq_sum_expectedVertexRevenue]
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  rw [expectedVertexRevenue_nonAdaptive_eq, expectedVertexRevenue_nonAdaptive_eq]
  have hmemS : v ∈ S₁ ↔ e v ∈ S₂ := by
    rw [hS, Finset.mem_map]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨u, hu, hue⟩ ↦ (e.injective hue) ▸ hu⟩
  change (if v ∈ S₁ then 0 else M.price (σ₁ v) * (thresholdMeasure (V₁ × V₁)).real
      {ω | v ∈ finalActive M G₁ S₁ (NonAdaptiveStrategy.toAdaptive σ₁) ω}) =
    if e v ∈ S₂ then 0 else M.price (σ₂ (e v)) * (thresholdMeasure (V₂ × V₂)).real
      {ω | e v ∈ finalActive M G₂ S₂ (NonAdaptiveStrategy.toAdaptive σ₂) ω}
  by_cases hv : v ∈ S₁
  · have hev : e v ∈ S₂ := hmemS.mp hv
    simp only [hv, hev, ↓reduceIte]
  · have hev : e v ∉ S₂ := mt hmemS.mpr hv
    simp only [hv, hev, ↓reduceIte]
    congr 1
    let A₂ : Set (V₂ × V₂ → ℝ) :=
      {ω₂ | e v ∈ finalActive M G₂ S₂ (NonAdaptiveStrategy.toAdaptive σ₂) ω₂}
    have hA₂ : MeasurableSet A₂ :=
      measurableSet_mem_finalActive M G₂ S₂ (NonAdaptiveStrategy.toAdaptive σ₂) (e v)
    have hpre : eΩ ⁻¹' A₂ =
        {ω₁ | v ∈ finalActive M G₁ S₁ (NonAdaptiveStrategy.toAdaptive σ₁) ω₁} := by
      ext ω₁
      change (e v ∈ finalActive (icmBuyerModel C) G₂ S₂ (NonAdaptiveStrategy.toAdaptive σ₂)
          (eΩ ω₁)) ↔
        (v ∈ finalActive (icmBuyerModel C) G₁ S₁ (NonAdaptiveStrategy.toAdaptive σ₁) ω₁)
      rw [mem_finalActive_icm_iff_liveReachable, mem_finalActive_icm_iff_liveReachable]
      exact (hreach_iff ω₁ v).symm
    have hmeas_eq := hmp.measure_preimage hA₂.nullMeasurableSet
    rw [hpre] at hmeas_eq
    simpa [Measure.real, A₂] using congrArg ENNReal.toReal hmeas_eq

/-- Optimal non-adaptive expected revenue in `icmBuyerModel` is invariant under graph
isomorphisms mapping `S₁` to `S₂`. -/
theorem optNonAdaptiveRevenue_icm_eq_of_iso (C : ICMCostFn)
    {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (S₁ : Finset V₁) (S₂ : Finset V₂) (hS : S₂ = S₁.map e.toEquiv.toEmbedding) :
    optNonAdaptiveRevenue (icmBuyerModel.{u} C) G₁ S₁ =
      optNonAdaptiveRevenue (icmBuyerModel.{u} C) G₂ S₂ := by
  have hS_symm : S₁ = S₂.map e.symm.toEquiv.toEmbedding := by
    ext v; simp only [hS, Finset.mem_map]
    exact ⟨fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, by simp⟩,
      fun ⟨w, ⟨u, hu, hwu⟩, hvw⟩ ↦ by
        have : u = v := by simpa [← hwu] using hvw
        exact this ▸ hu⟩
  refine le_antisymm ?_ ?_
  · refine optNonAdaptiveRevenue_le_of_forall _ _ _ fun σ₁ ↦ ?_
    have heq := expectedRevenue_icm_eq_of_iso C e.symm S₂ S₁ hS_symm σ₁
    rw [← heq]
    exact expectedRevenue_le_optNonAdaptiveRevenue _ _ _ _
  · refine optNonAdaptiveRevenue_le_of_forall _ _ _ fun σ₂ ↦ ?_
    have heq := expectedRevenue_icm_eq_of_iso C e S₁ S₂ hS σ₂
    rw [← heq]
    exact expectedRevenue_le_optNonAdaptiveRevenue _ _ _ _

/-! ### Decision Problem `TwoCouponOptimalStrategy` -/

/-- Decision-problem instance for optimal non-adaptive pricing in the two-coupon Independent
Cascade Model (`main.tex:1014-1033, 1138-1140`): a graph `G`, initial seed vertex `seed`, rational
activation probability `p = pNum / pDen ∈ (0, 1)`, and rational revenue threshold
`targetNum / targetDen`. -/
@[ext]
structure TwoCouponPricingInstance where
  /-- Social network graph. -/
  graph : Graph
  /-- Initial seed vertex label. -/
  seed : ℕ
  /-- Numerator of the two-coupon activation probability `p = pNum / pDen`. -/
  pNum : ℕ
  /-- Denominator of the two-coupon activation probability `p = pNum / pDen`. -/
  pDen : ℕ
  /-- Numerator of the target expected revenue threshold `targetNum / targetDen`. -/
  targetNum : ℕ
  /-- Denominator of the target expected revenue threshold `targetNum / targetDen`. -/
  targetDen : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `TwoCouponPricingInstance`. -/
enc_structure encTwoCouponPricingInstance : TwoCouponPricingInstance where
  graph : encGraph,
  seed : encNat,
  pNum : encNat,
  pDen : encNat,
  targetNum : encNat,
  targetDen : encNat

attribute [local fun_prop] encTwoCouponPricingInstance_graph_polyTime
  encTwoCouponPricingInstance_seed_polyTime encTwoCouponPricingInstance_pNum_polyTime
  encTwoCouponPricingInstance_pDen_polyTime encTwoCouponPricingInstance_targetNum_polyTime
  encTwoCouponPricingInstance_targetDen_polyTime encTwoCouponPricingInstance_mk_polyTime

/-- Decision language for **Theorem 2** (`\label{lem:twocoupon}`, `main.tex:1138-1140`):
instances `(G, s, pNum/pDen, targetNum/targetDen)` with `s ∈ V(G)`, `p ∈ (0, 1)`, `targetDen > 0`,
for which the optimal non-adaptive two-coupon `ICM` strategy achieves expected revenue at least
`targetNum / targetDen`. -/
def TwoCouponOptimalStrategy : Set TwoCouponPricingInstance :=
  {x | ∃ (hs : x.seed ∈ x.graph.vertices)
      (hp0 : 0 < (x.pNum : ℝ) / (x.pDen : ℝ))
      (hp1 : (x.pNum : ℝ) / (x.pDen : ℝ) < 1),
    0 < x.targetDen ∧
    (x.targetNum : ℝ) / (x.targetDen : ℝ) ≤
      optNonAdaptiveRevenue
        (icmBuyerModel.{0} (twoCouponCostFn ((x.pNum : ℝ) / (x.pDen : ℝ)) hp0 hp1))
        x.graph.induced {⟨x.seed, hs⟩}}

/-- Fixed NO-instance of `TwoCouponOptimalStrategy`: a single-vertex graph `{0}` with seed `0`
and threshold `1 > 0`. -/
def noTwoCouponInstance : TwoCouponPricingInstance :=
  ⟨⟨[0], []⟩, 0, 1, 2, 1, 1⟩

/-- `noTwoCouponInstance` is not in `TwoCouponOptimalStrategy` (optimal revenue on a 1-vertex
seed-only graph is `0 < 1`). -/
theorem noTwoCouponInstance_notMem : noTwoCouponInstance ∉ TwoCouponOptimalStrategy := by
  rintro ⟨hs, hp0, hp1, -, hle⟩
  have hopt0 : optNonAdaptiveRevenue
      (icmBuyerModel.{0}
        (twoCouponCostFn ((noTwoCouponInstance.pNum : ℝ) / (noTwoCouponInstance.pDen : ℝ)) hp0 hp1))
      noTwoCouponInstance.graph.induced {⟨0, hs⟩} ≤ 0 := by
    refine optNonAdaptiveRevenue_le_of_forall _ _ _ fun σ ↦ ?_
    rw [expectedRevenue_eq_sum_expectedVertexRevenue]
    have hzero : ∀ v : {u // u ∈ noTwoCouponInstance.graph.vertices},
        expectedVertexRevenue _ noTwoCouponInstance.graph.induced {⟨0, hs⟩}
          (NonAdaptiveStrategy.toAdaptive σ) v = 0 := fun v ↦ by
      have hv0 : v = ⟨0, hs⟩ := Subtype.ext (List.mem_singleton.mp v.2)
      rw [hv0, expectedVertexRevenue_nonAdaptive_eq]
      simp only [Finset.mem_singleton, ↓reduceIte]
    rw [Finset.sum_eq_zero fun v _ ↦ hzero v]
  dsimp only [noTwoCouponInstance] at hle hopt0
  norm_num at hle
  linarith

/-- Non-vacuity witness: `TwoCouponOptimalStrategy` is nonempty (threshold `0` on a single-vertex
graph is trivially attained). -/
theorem twoCouponOptimalStrategy_nonempty :
    (⟨⟨[0], []⟩, 0, 1, 2, 0, 1⟩ : TwoCouponPricingInstance) ∈ TwoCouponOptimalStrategy := by
  have hs : (0 : ℕ) ∈ ([0] : List ℕ) := by simp
  have hp0 : (0 : ℝ) < ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
  have hp1 : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < 1 := by norm_num
  refine ⟨hs, hp0, hp1, show 0 < (1 : ℕ) by omega, ?_⟩
  have h0 : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := by norm_num
  rw [h0]
  have hge := expectedRevenue_le_optNonAdaptiveRevenue
    (icmBuyerModel.{0} (twoCouponCostFn _ hp0 hp1))
    (⟨[0], []⟩ : Graph).induced {⟨0, hs⟩}
    (twoCouponStrategy _ hp0 hp1 fun _ ↦ true)
  have hnn : 0 ≤ expectedRevenue (icmBuyerModel.{0} (twoCouponCostFn _ hp0 hp1))
      (⟨[0], []⟩ : Graph).induced {⟨0, hs⟩}
      (NonAdaptiveStrategy.toAdaptive (twoCouponStrategy _ hp0 hp1 fun _ ↦ true)) := by
    rw [expectedRevenue_eq_sum_expectedVertexRevenue]
    exact Finset.sum_nonneg fun _ _ ↦ expectedVertexRevenue_nonneg _ _ _ _ _
  linarith

/-! ### Executable Four-Layer Graph Construction and Isomorphism -/

namespace FourLayerCslib

/-- Vertex label for the singleton seed `s` of the four-layer graph. -/
@[expose] def flSeed : ℕ := Nat.pair 0 0

/-- Vertex label for `layer1 a` (`a < H'.distinctVertices.length`). -/
@[expose] def flLayer1 (a : ℕ) : ℕ := Nat.pair 1 a

/-- Vertex label for `layer2 eIdx` (`eIdx < (canonEdges H').length`). -/
@[expose] def flLayer2 (eIdx : ℕ) : ℕ := Nat.pair 2 eIdx

/-- Vertex label for `layer3 eIdx j` (`j < 80`). -/
@[expose] def flLayer3 (eIdx j : ℕ) : ℕ := Nat.pair 3 (Nat.pair eIdx j)

/-- Canonical list of ordered pairs `(a, b)` with `a < b < H'.distinctVertices.length` representing
each undirected edge of `H'.induced` exactly once. -/
def canonEdges (H' : Graph) : List (ℕ × ℕ) :=
  let vs := H'.distinctVertices
  let n := vs.length
  (List.range n).flatMap fun a ↦
    ((List.range n).filter fun b ↦ decide (a < b) &&
      H'.adjBool (vs.getD a 0) (vs.getD b 0)).map fun b ↦ (a, b)

/-- Vertex list of the executable four-layer graph with `k = 80` pendant leaves per edge. -/
def flVertices (H' : Graph) : List ℕ :=
  let n := H'.distinctVertices.length
  let m := (canonEdges H').length
  [flSeed] ++ (List.range n).map flLayer1 ++ (List.range m).map flLayer2 ++
    (List.range m).flatMap fun eIdx ↦ (List.range 80).map fun j ↦ flLayer3 eIdx j

/-- Edge list of the executable four-layer graph with `k = 80` pendant leaves per edge. -/
def flEdges (H' : Graph) : List (ℕ × ℕ) :=
  let n := H'.distinctVertices.length
  let es := canonEdges H'
  let m := es.length
  (List.range n).map (fun a ↦ (flSeed, flLayer1 a)) ++
    (es.zipIdx.flatMap fun p ↦ [(flLayer1 p.1.1, flLayer2 p.2), (flLayer1 p.1.2, flLayer2 p.2)]) ++
    (List.range m).flatMap fun eIdx ↦ (List.range 80).map fun j ↦ (flLayer2 eIdx, flLayer3 eIdx j)

/-- Executable `Cslib.Complexity.Graph` encoding `fourLayerGraph H'.induced 80`. -/
def fourLayerCslibGraph (H' : Graph) : Graph :=
  ⟨flVertices H', flEdges H'⟩

lemma flLayer1_inj {a₁ a₂ : ℕ} : flLayer1 a₁ = flLayer1 a₂ ↔ a₁ = a₂ := by
  simp [flLayer1, Nat.pair_eq_pair]

lemma flLayer2_inj {e₁ e₂ : ℕ} : flLayer2 e₁ = flLayer2 e₂ ↔ e₁ = e₂ := by
  simp [flLayer2, Nat.pair_eq_pair]

lemma flLayer3_inj {e₁ j₁ e₂ j₂ : ℕ} :
    flLayer3 e₁ j₁ = flLayer3 e₂ j₂ ↔ e₁ = e₂ ∧ j₁ = j₂ := by
  simp [flLayer3, Nat.pair_eq_pair]

lemma flSeed_ne_layer1 (a : ℕ) : flSeed ≠ flLayer1 a := by simp [flSeed, flLayer1, Nat.pair_eq_pair]
lemma flSeed_ne_layer2 (e : ℕ) : flSeed ≠ flLayer2 e := by simp [flSeed, flLayer2, Nat.pair_eq_pair]
lemma flSeed_ne_layer3 (e j : ℕ) : flSeed ≠ flLayer3 e j := by
  simp [flSeed, flLayer3, Nat.pair_eq_pair]
lemma flLayer1_ne_seed (a : ℕ) : flLayer1 a ≠ flSeed := (flSeed_ne_layer1 a).symm
lemma flLayer2_ne_seed (e : ℕ) : flLayer2 e ≠ flSeed := (flSeed_ne_layer2 e).symm
lemma flLayer3_ne_seed (e j : ℕ) : flLayer3 e j ≠ flSeed := (flSeed_ne_layer3 e j).symm
lemma flLayer1_ne_layer2 (a e : ℕ) : flLayer1 a ≠ flLayer2 e := by
  simp [flLayer1, flLayer2, Nat.pair_eq_pair]
lemma flLayer2_ne_layer1 (e a : ℕ) : flLayer2 e ≠ flLayer1 a := (flLayer1_ne_layer2 a e).symm
lemma flLayer1_ne_layer3 (a e j : ℕ) : flLayer1 a ≠ flLayer3 e j := by
  simp [flLayer1, flLayer3, Nat.pair_eq_pair]
lemma flLayer3_ne_layer1 (e j a : ℕ) : flLayer3 e j ≠ flLayer1 a := (flLayer1_ne_layer3 a e j).symm
lemma flLayer2_ne_layer3 (e₁ e₂ j : ℕ) : flLayer2 e₁ ≠ flLayer3 e₂ j := by
  simp [flLayer2, flLayer3, Nat.pair_eq_pair]
lemma flLayer3_ne_layer2 (e₂ j e₁ : ℕ) : flLayer3 e₂ j ≠ flLayer2 e₁ :=
  (flLayer2_ne_layer3 e₁ e₂ j).symm

lemma mem_canonEdges {H' : Graph} {p : ℕ × ℕ} :
    p ∈ canonEdges H' ↔
      p.1 < H'.distinctVertices.length ∧ p.2 < H'.distinctVertices.length ∧ p.1 < p.2 ∧
      H'.toSimpleGraph.Adj (H'.distinctVertices.getD p.1 0) (H'.distinctVertices.getD p.2 0) := by
  rcases p with ⟨a, b⟩
  simp only [canonEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', ⟨hb', hlt, hadj⟩, rfl, rfl⟩
    exact ⟨ha', hb', hlt, hadj⟩
  · rintro ⟨ha, hb, hlt, hadj⟩
    exact ⟨a, ha, b, ⟨hb, hlt, hadj⟩, rfl, rfl⟩

lemma nodup_canonEdges (H' : Graph) : (canonEdges H').Nodup := by
  unfold canonEdges
  refine List.nodup_flatMap.mpr ⟨fun a _ ↦ ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun _ _ h ↦ (Prod.mk.inj h).2
  · exact List.nodup_range.imp fun hne p h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
      exact hne (Prod.mk.inj heq).1.symm

/-- Bijection between indices into `canonEdges H'` and `H'.induced.edgeFinset`. -/
noncomputable def canonEdgeEquiv (H' : Graph) :
    Fin (canonEdges H').length ≃ H'.induced.edgeFinset := by
  let f : Fin (canonEdges H').length → H'.induced.edgeFinset := fun i ↦
    let p := (canonEdges H')[i.1]'i.2
    have hp := mem_canonEdges.mp (List.getElem_mem i.2)
    ⟨s(H'.vertexEquiv ⟨p.1, hp.1⟩, H'.vertexEquiv ⟨p.2, hp.2.1⟩),
      SimpleGraph.mem_edgeFinset.mpr (by
        change H'.induced.Adj _ _
        rw [Graph.induced_adj, Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
        exact hp.2.2.2)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i₁ i₂ heq
      have h1 := mem_canonEdges.mp (List.getElem_mem i₁.2)
      have h2 := mem_canonEdges.mp (List.getElem_mem i₂.2)
      have hsym : s(H'.vertexEquiv ⟨(canonEdges H')[i₁.1].1, h1.1⟩,
          H'.vertexEquiv ⟨(canonEdges H')[i₁.1].2, h1.2.1⟩) =
          s(H'.vertexEquiv ⟨(canonEdges H')[i₂.1].1, h2.1⟩,
          H'.vertexEquiv ⟨(canonEdges H')[i₂.1].2, h2.2.1⟩) :=
        congrArg Subtype.val heq
      have hpeq : (canonEdges H')[i₁.1]'i₁.2 = (canonEdges H')[i₂.1]'i₂.2 := by
        rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (congrArg Fin.val (H'.vertexEquiv.injective ha))
            (congrArg Fin.val (H'.vertexEquiv.injective hb))
        · have h12 := congrArg Fin.val (H'.vertexEquiv.injective ha)
          have h21 := congrArg Fin.val (H'.vertexEquiv.injective hb)
          dsimp only at h12 h21
          have := h1.2.2.1; have := h2.2.2.1; omega
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_canonEdges H')).mp hpeq)
    · intro e
      have he := SimpleGraph.mem_edgeFinset.mp e.2
      induction h : e.1 using Sym2.ind with
      | _ u v =>
        rw [h] at he
        have he' : H'.induced.Adj u v := he
        let a := H'.vertexEquiv.symm u
        let b := H'.vertexEquiv.symm v
        have hne : a.1 ≠ b.1 := fun hab ↦ he'.ne (by
          have : a = b := Fin.ext hab
          exact H'.vertexEquiv.symm.injective this)
        have hu_eq : H'.distinctVertices.getD a.1 0 = u.1 := by
          simpa [a] using (Graph.vertexEquiv_apply H' a).symm
        have hv_eq : H'.distinctVertices.getD b.1 0 = v.1 := by
          simpa [b] using (Graph.vertexEquiv_apply H' b).symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : (a.1, b.1) ∈ canonEdges H' :=
            mem_canonEdges.mpr ⟨a.2, b.2, hlt, by rw [hu_eq, hv_eq]; exact Graph.induced_adj.mp he'⟩
          obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem
          refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
          dsimp only [f]
          have h1 : (canonEdges H')[idx].1 = a.1 := congrArg Prod.fst hidx_eq
          have h2 : (canonEdges H')[idx].2 = b.1 := congrArg Prod.snd hidx_eq
          have hp' := mem_canonEdges.mp (List.getElem_mem hidx)
          have hu' : H'.vertexEquiv ⟨(canonEdges H')[idx].1, hp'.1⟩ = u := by
            have : (⟨(canonEdges H')[idx].1, hp'.1⟩ : Fin _) = a := Fin.ext h1
            rw [this]; simp [a]
          have hv' : H'.vertexEquiv ⟨(canonEdges H')[idx].2, hp'.2.1⟩ = v := by
            have : (⟨(canonEdges H')[idx].2, hp'.2.1⟩ : Fin _) = b := Fin.ext h2
            rw [this]; simp [b]
          rw [hu', hv', h]
        · have hmem : (b.1, a.1) ∈ canonEdges H' :=
            mem_canonEdges.mpr
              ⟨b.2, a.2, hgt, by rw [hv_eq, hu_eq]; exact (Graph.induced_adj.mp he').symm⟩
          obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem
          refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
          dsimp only [f]
          have h1 : (canonEdges H')[idx].1 = b.1 := congrArg Prod.fst hidx_eq
          have h2 : (canonEdges H')[idx].2 = a.1 := congrArg Prod.snd hidx_eq
          have hp' := mem_canonEdges.mp (List.getElem_mem hidx)
          have hv' : H'.vertexEquiv ⟨(canonEdges H')[idx].1, hp'.1⟩ = v := by
            have : (⟨(canonEdges H')[idx].1, hp'.1⟩ : Fin _) = b := Fin.ext h1
            rw [this]; simp [b]
          have hu' : H'.vertexEquiv ⟨(canonEdges H')[idx].2, hp'.2.1⟩ = u := by
            have : (⟨(canonEdges H')[idx].2, hp'.2.1⟩ : Fin _) = a := Fin.ext h2
            rw [this]; simp [a]
          rw [hv', hu', h, Sym2.eq_swap]
  exact Equiv.ofBijective f hbij

/-- Exact edge-count identity: `(canonEdges H').length = H'.induced.edgeFinset.card`. -/
theorem length_canonEdges_eq_card_edgeFinset (H' : Graph) :
    (canonEdges H').length = H'.induced.edgeFinset.card := by
  have := Fintype.card_congr (canonEdgeEquiv H')
  simpa only [Fintype.card_fin, Fintype.card_coe] using this

lemma mem_flVertices {H' : Graph} {v : ℕ} :
    v ∈ (fourLayerCslibGraph H').vertices ↔
      v = flSeed ∨
      (∃ a < H'.distinctVertices.length, v = flLayer1 a) ∨
      (∃ eIdx < (canonEdges H').length, v = flLayer2 eIdx) ∨
      (∃ eIdx < (canonEdges H').length, ∃ j < 80, v = flLayer3 eIdx j) := by
  simp only [fourLayerCslibGraph, flVertices, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (((rfl | ⟨a, ha, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, j, hj, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, he, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e, he, j, hj, rfl⟩))
  · rintro (rfl | ⟨a, ha, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, j, hj, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩))
    · exact Or.inl (Or.inr ⟨e, he, rfl⟩)
    · exact Or.inr ⟨e, he, j, hj, rfl⟩

lemma flSeed_mem_vertices (H' : Graph) : flSeed ∈ (fourLayerCslibGraph H').vertices :=
  mem_flVertices.mpr (Or.inl rfl)

private noncomputable def flToV (H' : Graph) :
    FourLayerVertex H'.induced 80 → {v // v ∈ (fourLayerCslibGraph H').vertices}
  | .seed => ⟨flSeed, flSeed_mem_vertices H'⟩
  | .layer1 u =>
    let a := H'.vertexEquiv.symm u
    ⟨flLayer1 a.1, mem_flVertices.mpr (Or.inr (Or.inl ⟨a.1, a.2, rfl⟩))⟩
  | .layer2 e =>
    let eIdx := (canonEdgeEquiv H').symm e
    ⟨flLayer2 eIdx.1, mem_flVertices.mpr (Or.inr (Or.inr (Or.inl ⟨eIdx.1, eIdx.2, rfl⟩)))⟩
  | .layer3 e j =>
    let eIdx := (canonEdgeEquiv H').symm e
    ⟨flLayer3 eIdx.1 j.1,
      mem_flVertices.mpr (Or.inr (Or.inr (Or.inr ⟨eIdx.1, eIdx.2, j.1, j.2, rfl⟩)))⟩

private lemma flToV_bijective (H' : Graph) : Function.Bijective (flToV H') := by
  let toV := flToV H'
  constructor
  · intro x y hxy
    have hval : (toV x).1 = (toV y).1 := congrArg Subtype.val hxy
    cases x with
    | seed =>
      cases y with
      | seed => rfl
      | layer1 _ => exact (flSeed_ne_layer1 _ hval).elim
      | layer2 _ => exact (flSeed_ne_layer2 _ hval).elim
      | layer3 _ _ => exact (flSeed_ne_layer3 _ _ hval).elim
    | layer1 u₁ =>
      cases y with
      | seed => exact (flSeed_ne_layer1 _ hval.symm).elim
      | layer1 u₂ =>
        exact congrArg FourLayerVertex.layer1
          (H'.vertexEquiv.symm.injective (Fin.ext (flLayer1_inj.mp hval)))
      | layer2 _ => exact (flLayer1_ne_layer2 _ _ hval).elim
      | layer3 _ _ => exact (flLayer1_ne_layer3 _ _ _ hval).elim
    | layer2 e₁ =>
      cases y with
      | seed => exact (flSeed_ne_layer2 _ hval.symm).elim
      | layer1 _ => exact (flLayer1_ne_layer2 _ _ hval.symm).elim
      | layer2 e₂ =>
        exact congrArg FourLayerVertex.layer2
          ((canonEdgeEquiv H').symm.injective (Fin.ext (flLayer2_inj.mp hval)))
      | layer3 _ _ => exact (flLayer2_ne_layer3 _ _ _ hval).elim
    | layer3 e₁ j₁ =>
      cases y with
      | seed => exact (flSeed_ne_layer3 _ _ hval.symm).elim
      | layer1 _ => exact (flLayer1_ne_layer3 _ _ _ hval.symm).elim
      | layer2 _ => exact (flLayer2_ne_layer3 _ _ _ hval.symm).elim
      | layer3 e₂ j₂ =>
        obtain ⟨he, hj⟩ := flLayer3_inj.mp hval
        have he' : e₁ = e₂ := (canonEdgeEquiv H').symm.injective (Fin.ext he)
        have hj' : j₁ = j₂ := Fin.ext hj
        rw [he', hj']
  · intro v
    rcases mem_flVertices.mp v.2 with hv | ⟨a, ha, hv⟩ | ⟨eIdx, he, hv⟩ | ⟨eIdx, he, j, hj, hv⟩
    · exact ⟨.seed, Subtype.ext hv.symm⟩
    · refine ⟨.layer1 (H'.vertexEquiv ⟨a, ha⟩), Subtype.ext ?_⟩
      simp [flToV, hv]
    · refine ⟨.layer2 (canonEdgeEquiv H' ⟨eIdx, he⟩), Subtype.ext ?_⟩
      simp [flToV, hv]
    · refine ⟨.layer3 (canonEdgeEquiv H' ⟨eIdx, he⟩) ⟨j, hj⟩, Subtype.ext ?_⟩
      simp [flToV, hv]

private lemma flToV_adj_iff (H' : Graph) (x y : FourLayerVertex H'.induced 80) :
    (fourLayerCslibGraph H').induced.Adj (flToV H' x) (flToV H' y) ↔
      (fourLayerGraph H'.induced 80).Adj x y := by
  let n := H'.distinctVertices.length
  let m := (canonEdges H').length
  let toV := flToV H'
  have hmem_flEdges : ∀ x y : ℕ, (x, y) ∈ flEdges H' ↔
      (∃ a < n, x = flSeed ∧ y = flLayer1 a) ∨
      (∃ (eIdx : ℕ) (he : eIdx < m),
        (x = flLayer1 ((canonEdges H')[eIdx]'he).1 ∨ x = flLayer1 ((canonEdges H')[eIdx]'he).2) ∧
        y = flLayer2 eIdx) ∨
      (∃ eIdx < m, ∃ j < 80, x = flLayer2 eIdx ∧ y = flLayer3 eIdx j) := by
    intro x y
    simp only [flEdges, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?,
      List.getElem?_eq_some_iff]
    constructor
    · rintro ((⟨a, ha, h1, h2⟩ | ⟨⟨p, eIdx⟩, ⟨he, hp⟩, hpair⟩) | ⟨eIdx, he, j, hj, h1, h2⟩)
      · exact Or.inl ⟨a, ha, h1.symm, h2.symm⟩
      · dsimp only at he hp hpair
        refine Or.inr (Or.inl ⟨eIdx, he, ?_⟩)
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl (by rw [hp]; exact h1), h2⟩
        · exact ⟨Or.inr (by rw [hp]; exact h1), h2⟩
      · exact Or.inr (Or.inr ⟨eIdx, he, j, hj, h1.symm, h2.symm⟩)
    · rintro (⟨a, ha, rfl, rfl⟩ | ⟨eIdx, he, h1 | h1, rfl⟩ | ⟨eIdx, he, j, hj, rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨a, ha, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨((canonEdges H')[eIdx]'he, eIdx), ⟨he, rfl⟩, Or.inl ⟨h1, rfl⟩⟩)
      · exact Or.inl (Or.inr ⟨((canonEdges H')[eIdx]'he, eIdx), ⟨he, rfl⟩, Or.inr ⟨h1, rfl⟩⟩)
      · exact Or.inr ⟨eIdx, he, j, hj, rfl, rfl⟩
  have hmem_e_iff : ∀ (u : {v // v ∈ H'.vertices}) (e : H'.induced.edgeFinset),
      u ∈ e.1 ↔
        (H'.vertexEquiv.symm u).1 = ((canonEdges H')[((canonEdgeEquiv H').symm e).1]'
            ((canonEdgeEquiv H').symm e).2).1 ∨
        (H'.vertexEquiv.symm u).1 = ((canonEdges H')[((canonEdgeEquiv H').symm e).1]'
            ((canonEdgeEquiv H').symm e).2).2 := by
    intro u e
    let i := (canonEdgeEquiv H').symm e
    have hi_eq : canonEdgeEquiv H' i = e := (canonEdgeEquiv H').apply_symm_apply e
    have he1 : e.1 = s(H'.vertexEquiv ⟨((canonEdges H')[i.1]'i.2).1,
          (mem_canonEdges.mp (List.getElem_mem i.2)).1⟩,
        H'.vertexEquiv ⟨((canonEdges H')[i.1]'i.2).2,
          (mem_canonEdges.mp (List.getElem_mem i.2)).2.1⟩) := by
      rw [← hi_eq]; rfl
    rw [he1, Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (by simp [i])
      · exact Or.inr (by simp [i])
    · rintro (h | h)
      · left; exact H'.vertexEquiv.symm.injective (Fin.ext (by simpa [i] using h))
      · right; exact H'.vertexEquiv.symm.injective (Fin.ext (by simpa [i] using h))
  have hdir : ∀ x y : FourLayerVertex H'.induced 80,
      ((toV x).1, (toV y).1) ∈ flEdges H' ↔
        (x = .seed ∧ ∃ u, y = .layer1 u) ∨
        (∃ u e, x = .layer1 u ∧ y = .layer2 e ∧ u ∈ e.1) ∨
        (∃ e j, x = .layer2 e ∧ y = .layer3 e j) := by
    intro x y
    rw [hmem_flEdges]
    cases x with
    | seed =>
      cases y with
      | seed => simp [toV, flToV, flSeed_ne_layer1, flSeed_ne_layer2, flSeed_ne_layer3]
      | layer1 u =>
        simp only [toV, flToV, flSeed_ne_layer1, flSeed_ne_layer2, flLayer1_ne_layer2,
          flLayer1_ne_layer3, flLayer1_inj, true_and, false_and, and_false, exists_false, or_false,
          reduceCtorEq, FourLayerVertex.layer1.injEq, exists_eq', iff_true]
        exact ⟨(H'.vertexEquiv.symm u).1, (H'.vertexEquiv.symm u).2, rfl⟩
      | layer2 e =>
        simp [toV, flToV, flSeed_ne_layer1, flSeed_ne_layer2, flLayer2_ne_layer1,
          flLayer2_ne_layer3]
      | layer3 e j =>
        simp [toV, flToV, flSeed_ne_layer1, flSeed_ne_layer2, flLayer3_ne_layer1,
          flLayer3_ne_layer2]
    | layer1 u =>
      cases y with
      | seed => simp [toV, flToV, flLayer1_ne_seed, flLayer1_ne_layer2, flSeed_ne_layer2]
      | layer1 u' => simp [toV, flToV, flLayer1_ne_seed, flLayer1_ne_layer2, flLayer1_ne_layer3]
      | layer2 e =>
        simp only [toV, flToV, flLayer1_ne_seed, flLayer1_ne_layer2, flLayer2_ne_layer3,
          flLayer1_inj, flLayer2_inj, false_and, and_false, exists_false, false_or, or_false,
          reduceCtorEq, FourLayerVertex.layer1.injEq, FourLayerVertex.layer2.injEq]
        constructor
        · rintro ⟨eIdx, he, hmem, heq⟩
          have hidx : (canonEdgeEquiv H').symm e = ⟨eIdx, he⟩ := Fin.ext heq
          exact ⟨u, e, rfl, rfl, (hmem_e_iff u e).mpr (by simpa [hidx] using hmem)⟩
        · rintro ⟨_, _, rfl, rfl, hu⟩
          exact ⟨((canonEdgeEquiv H').symm e).1, ((canonEdgeEquiv H').symm e).2,
            (hmem_e_iff u e).mp hu, rfl⟩
      | layer3 e j =>
        simp [toV, flToV, flLayer1_ne_seed, flLayer1_ne_layer2, flLayer3_ne_layer2]
    | layer2 e =>
      cases y with
      | seed => simp [toV, flToV, flLayer2_ne_seed, flLayer2_ne_layer1, flSeed_ne_layer3]
      | layer1 u => simp [toV, flToV, flLayer2_ne_seed, flLayer2_ne_layer1, flLayer1_ne_layer3]
      | layer2 e' => simp [toV, flToV, flLayer2_ne_seed, flLayer2_ne_layer1, flLayer2_ne_layer3]
      | layer3 e' j =>
        simp only [toV, flToV, flLayer2_ne_seed, flLayer2_ne_layer1, flLayer2_inj, flLayer3_inj,
          false_and, and_false, exists_false, false_or, or_false, reduceCtorEq,
          FourLayerVertex.layer2.injEq, FourLayerVertex.layer3.injEq]
        constructor
        · rintro ⟨eIdx, he, j', hj', he1, he2, _⟩
          exact ⟨e, j, rfl,
            (canonEdgeEquiv H').symm.injective (Fin.ext (he2.trans he1.symm)), rfl⟩
        · rintro ⟨_, _, h1, h2, _⟩
          exact ⟨((canonEdgeEquiv H').symm e).1, ((canonEdgeEquiv H').symm e).2, j.1, j.2,
            rfl, by rw [h2, ← h1], rfl⟩
    | layer3 e j =>
      cases y <;> simp [toV, flToV, flLayer3_ne_seed, flLayer3_ne_layer1, flLayer3_ne_layer2]
  have hne_of_dir : ∀ a b : FourLayerVertex H'.induced 80,
      ((toV a).1, (toV b).1) ∈ flEdges H' → (toV a).1 ≠ (toV b).1 := by
    intro a b h
    rw [hdir] at h
    rcases h with ⟨rfl, u, rfl⟩ | ⟨u, e, rfl, rfl, _⟩ | ⟨e, j, rfl, rfl⟩
    · exact flSeed_ne_layer1 _
    · exact flLayer1_ne_layer2 _ _
    · exact flLayer2_ne_layer3 _ _ _
  change (fourLayerCslibGraph H').toSimpleGraph.Adj (toV x).1 (toV y).1 ↔
    (fourLayerGraph H'.induced 80).Adj x y
  rw [Graph.toSimpleGraph_adj]
  change (toV x).1 ≠ (toV y).1 ∧
      (((toV x).1, (toV y).1) ∈ flEdges H' ∨ ((toV y).1, (toV x).1) ∈ flEdges H') ↔
    (fourLayerGraph H'.induced 80).Adj x y
  have hdrop :
      ((toV x).1 ≠ (toV y).1 ∧
        (((toV x).1, (toV y).1) ∈ flEdges H' ∨ ((toV y).1, (toV x).1) ∈ flEdges H')) ↔
      (((toV x).1, (toV y).1) ∈ flEdges H' ∨ ((toV y).1, (toV x).1) ∈ flEdges H') :=
    ⟨And.right, fun h ↦ ⟨h.elim (hne_of_dir x y) (fun h' ↦ (hne_of_dir y x h').symm), h⟩⟩
  rw [hdrop, hdir x y, hdir y x, fourLayerGraph_adj_iff]
  constructor
  · rintro ((h | h | h) | (h | h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rintro (h | h | h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- Graph isomorphism between `(fourLayerCslibGraph H').induced` and `fourLayerGraph H'.induced 80`
sending `flSeed` to `FourLayerVertex.seed`. -/
noncomputable def fourLayerIso (H' : Graph) :
    (fourLayerCslibGraph H').induced ≃g fourLayerGraph H'.induced 80 :=
  ({ toEquiv := Equiv.ofBijective (flToV H') (flToV_bijective H')
     map_rel_iff' := flToV_adj_iff H' _ _ } :
    fourLayerGraph H'.induced 80 ≃g (fourLayerCslibGraph H').induced).symm

theorem fourLayerIso_seed (H' : Graph) :
    fourLayerIso H' ⟨flSeed, flSeed_mem_vertices H'⟩ = .seed := by
  apply (fourLayerIso H').symm.injective
  rw [RelIso.symm_apply_apply]
  change ⟨flSeed, flSeed_mem_vertices H'⟩ = flToV H' .seed
  rfl

/-! #### Polynomial-Time Computability of `fourLayerCslibGraph` -/

theorem computableInPolyTime_flLayer1 :
    ComputableInPolyTime flLayer1 encUnary encNat := by
  unfold flLayer1
  exact unary_to_binary.comp (by fun_prop)

theorem computableInPolyTime_flLayer2 :
    ComputableInPolyTime flLayer2 encUnary encNat := by
  unfold flLayer2
  exact unary_to_binary.comp (by fun_prop)

theorem computableInPolyTime_flLayer3 :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ flLayer3 p.1 p.2)
      (encPair encUnary encUnary) encNat := by
  unfold flLayer3
  exact unary_to_binary.comp (by fun_prop)

theorem computableInPolyTime_flLayer1_comp {γ : Type} {enc : γ ↪ List Bool} {a : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x ↦ flLayer1 (a x)) enc encNat :=
  computableInPolyTime_flLayer1.comp' ha

theorem computableInPolyTime_flLayer2_comp {γ : Type} {enc : γ ↪ List Bool} {e : γ → ℕ}
    (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun x ↦ flLayer2 (e x)) enc encNat :=
  computableInPolyTime_flLayer2.comp' he

theorem computableInPolyTime_flLayer3_comp {γ : Type} {enc : γ ↪ List Bool} {e j : γ → ℕ}
    (he : ComputableInPolyTime e enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x ↦ flLayer3 (e x) (j x)) enc encNat :=
  computableInPolyTime_flLayer3.comp' (he.prod hj)

theorem computableInPolyTime_canonEdges :
    ComputableInPolyTime canonEdges encGraph (encList (encPair encUnary encUnary)) := by
  unfold canonEdges
  have hn : ComputableInPolyTime (fun H' : Graph ↦ H'.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hrn : ComputableInPolyTime (fun H' : Graph ↦ List.range H'.distinctVertices.length)
      encGraph (encList encUnary) := range.comp' hn
  have hpred : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ ↦ decide (q.1.2 < q.2) &&
        q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0) (q.1.1.distinctVertices.getD q.2 0))
      (encPair (encPair encGraph encUnary) encUnary) encBool := by
    fun_prop
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (List.range p.1.distinctVertices.length).filter fun b ↦
        decide (p.2 < b) &&
          p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD b 0))
      (encPair encGraph encUnary) (encList encUnary) :=
    filterWithInput (hrn.comp' (fst encGraph encUnary)) hpred
  have hmap : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        ((List.range p.1.distinctVertices.length).filter fun b ↦ decide (p.2 < b) &&
          p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD b 0)).map
            fun b ↦ (p.2, b))
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) :=
    mapWithInput hfilt
      (((snd encGraph encUnary).comp' (fst (encPair encGraph encUnary) encUnary)).prod
        (snd (encPair encGraph encUnary) encUnary))
  exact flatMapWithInput hrn hmap

theorem computableInPolyTime_flVertices :
    ComputableInPolyTime flVertices encGraph (encList encNat) := by
  unfold flVertices
  have hn : ComputableInPolyTime (fun H' : Graph ↦ H'.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun H' : Graph ↦ (canonEdges H').length) encGraph encUnary :=
    (length_list (encPair encUnary encUnary)).comp' computableInPolyTime_canonEdges
  have hrn : ComputableInPolyTime (fun H' : Graph ↦ List.range H'.distinctVertices.length)
      encGraph (encList encUnary) := range.comp' hn
  have hrm : ComputableInPolyTime (fun H' : Graph ↦ List.range (canonEdges H').length)
      encGraph (encList encUnary) := range.comp' hm
  have h0 : ComputableInPolyTime (fun _ : Graph ↦ [flSeed]) encGraph (encList encNat) :=
    const [flSeed]
  have h1 : ComputableInPolyTime
      (fun H' : Graph ↦ (List.range H'.distinctVertices.length).map flLayer1)
      encGraph (encList encNat) :=
    (map computableInPolyTime_flLayer1).comp' hrn
  have h2 : ComputableInPolyTime
      (fun H' : Graph ↦ (List.range (canonEdges H').length).map flLayer2)
      encGraph (encList encNat) :=
    (map computableInPolyTime_flLayer2).comp' hrm
  have h3_inner : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (List.range 80).map fun j ↦ flLayer3 p.2 j)
      (encPair encGraph encUnary) (encList encNat) :=
    mapConst (List.range 80) fun j _ ↦
      computableInPolyTime_flLayer3_comp (snd encGraph encUnary) (const j)
  have h3 : ComputableInPolyTime
      (fun H' : Graph ↦ (List.range (canonEdges H').length).flatMap fun eIdx ↦
        (List.range 80).map fun j ↦ flLayer3 eIdx j)
      encGraph (encList encNat) :=
    flatMapWithInput hrm h3_inner
  exact listAppend' (listAppend' (listAppend' h0 h1) h2) h3

theorem computableInPolyTime_flEdges :
    ComputableInPolyTime flEdges encGraph (encList (encPair encNat encNat)) := by
  unfold flEdges
  let encE := encPair encNat encNat
  have hn : ComputableInPolyTime (fun H' : Graph ↦ H'.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun H' : Graph ↦ (canonEdges H').length) encGraph encUnary :=
    (length_list (encPair encUnary encUnary)).comp' computableInPolyTime_canonEdges
  have hrn : ComputableInPolyTime (fun H' : Graph ↦ List.range H'.distinctVertices.length)
      encGraph (encList encUnary) := range.comp' hn
  have hrm : ComputableInPolyTime (fun H' : Graph ↦ List.range (canonEdges H').length)
      encGraph (encList encUnary) := range.comp' hm
  have h1 : ComputableInPolyTime
      (fun H' : Graph ↦ (List.range H'.distinctVertices.length).map fun a ↦ (flSeed, flLayer1 a))
      encGraph (encList encE) :=
    (map ((const flSeed).prod computableInPolyTime_flLayer1)).comp' hrn
  let encZ := encPair (encPair encUnary encUnary) encUnary
  have hzip : ComputableInPolyTime (fun H' : Graph ↦ (canonEdges H').zipIdx)
      encGraph (encList encZ) :=
    (zipIdx (encPair encUnary encUnary)).comp' computableInPolyTime_canonEdges
  have h2_inner : ComputableInPolyTime
      (fun q : Graph × ((ℕ × ℕ) × ℕ) ↦
        [(flLayer1 q.2.1.1, flLayer2 q.2.2), (flLayer1 q.2.1.2, flLayer2 q.2.2)])
      (encPair encGraph encZ) (encList encE) := by
    have hp : ComputableInPolyTime (fun q : Graph × ((ℕ × ℕ) × ℕ) ↦ q.2.1)
        (encPair encGraph encZ) (encPair encUnary encUnary) :=
      (fst (encPair encUnary encUnary) encUnary).comp' (snd encGraph encZ)
    have ha : ComputableInPolyTime (fun q : Graph × ((ℕ × ℕ) × ℕ) ↦ q.2.1.1)
        (encPair encGraph encZ) encUnary := (fst encUnary encUnary).comp' hp
    have hb : ComputableInPolyTime (fun q : Graph × ((ℕ × ℕ) × ℕ) ↦ q.2.1.2)
        (encPair encGraph encZ) encUnary := (snd encUnary encUnary).comp' hp
    have he : ComputableInPolyTime (fun q : Graph × ((ℕ × ℕ) × ℕ) ↦ q.2.2)
        (encPair encGraph encZ) encUnary :=
      (snd (encPair encUnary encUnary) encUnary).comp' (snd encGraph encZ)
    have he1 : ComputableInPolyTime
        (fun q : Graph × ((ℕ × ℕ) × ℕ) ↦ (flLayer1 q.2.1.1, flLayer2 q.2.2))
        (encPair encGraph encZ) encE :=
      (computableInPolyTime_flLayer1_comp ha).prod (computableInPolyTime_flLayer2_comp he)
    have he2 : ComputableInPolyTime
        (fun q : Graph × ((ℕ × ℕ) × ℕ) ↦ (flLayer1 q.2.1.2, flLayer2 q.2.2))
        (encPair encGraph encZ) encE :=
      (computableInPolyTime_flLayer1_comp hb).prod (computableInPolyTime_flLayer2_comp he)
    exact cons' he1 (cons' he2 (const []))
  have h2 : ComputableInPolyTime
      (fun H' : Graph ↦ (canonEdges H').zipIdx.flatMap fun p ↦
        [(flLayer1 p.1.1, flLayer2 p.2), (flLayer1 p.1.2, flLayer2 p.2)])
      encGraph (encList encE) :=
    flatMapWithInput hzip h2_inner
  have h3_inner : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (List.range 80).map fun j ↦ (flLayer2 p.2, flLayer3 p.2 j))
      (encPair encGraph encUnary) (encList encE) :=
    mapConst (List.range 80) fun j _ ↦
      (computableInPolyTime_flLayer2_comp (snd encGraph encUnary)).prod
        (computableInPolyTime_flLayer3_comp (snd encGraph encUnary) (const j))
  have h3 : ComputableInPolyTime
      (fun H' : Graph ↦ (List.range (canonEdges H').length).flatMap fun eIdx ↦
        (List.range 80).map fun j ↦ (flLayer2 eIdx, flLayer3 eIdx j))
      encGraph (encList encE) :=
    flatMapWithInput hrm h3_inner
  exact listAppend' (listAppend' h1 h2) h3

theorem computableInPolyTime_fourLayerCslibGraph :
    ComputableInPolyTime fourLayerCslibGraph encGraph encGraph :=
  encGraph_mk_polyTime computableInPolyTime_flVertices computableInPolyTime_flEdges

end FourLayerCslib

/-! ### Equivalence of `Graph.vertexCoverNum` and `minVertexCoverCard` -/

/-- `Cslib.Complexity.Graph.vertexCoverNum` coincides with `minVertexCoverCard` on `H.induced`. -/
theorem graph_vertexCoverNum_eq_minVertexCoverCard (H : Graph) :
    H.vertexCoverNum = minVertexCoverCard H.induced := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC_vc, hC_card⟩ := exists_minVertexCover H.induced
    have hmem : (⟨H, minVertexCoverCard H.induced⟩ : VertexCoverInstance) ∈ VertexCover := by
      refine mem_VertexCover_iff_mk.mpr ⟨C.image Subtype.val, ?_, ?_, ?_⟩
      · intro w hw
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
        exact u.2
      · intro u hu v hv hadj
        rcases isVertexCover_iff.mp hC_vc ⟨u, hu⟩ ⟨v, hv⟩ (Graph.induced_adj.mpr hadj) with h1 | h2
        · exact Or.inl (Finset.mem_image.mpr ⟨⟨u, hu⟩, h1, rfl⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨⟨v, hv⟩, h2, rfl⟩)
      · rw [Finset.card_image_of_injective _ Subtype.val_injective, hC_card]
    exact Graph.vertexCoverNum_le_of_mem_VertexCover hmem
  · obtain ⟨S, hSV, hScov, hScard⟩ :=
      mem_VertexCover_iff.mp (Graph.vertexCoverNum_mem_VertexCover H)
    let C : Finset {v // v ∈ H.vertices} := Finset.univ.filter fun u ↦ u.1 ∈ S
    have hC_vc : IsVertexCover H.induced C := isVertexCover_iff.mpr fun u v hadj ↦ by
      rcases hScov u.1 u.2 v.1 v.2 (Graph.induced_adj.mp hadj) with hu | hv
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    have hC_le : C.card ≤ S.card := by
      rw [← Finset.card_image_of_injective C Subtype.val_injective]
      refine Finset.card_le_card fun w hw ↦ ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hu).2
    dsimp only at hScard
    exact (minVertexCoverCard_le hC_vc).trans (hScard ▸ hC_le)

/-! ### Polynomial-Time Reduction `ThreeSATThree ≤_p TwoCouponOptimalStrategy` -/

/-- Decidable syntactic check for `3SAT-3`: every clause has width `≤ 3` and every variable occurs
at most `3` times in `φ`. -/
def isThreeSATThreeSyntax (φ : CNF ℕ) : Bool :=
  (φ.all fun c ↦ decide (c.length ≤ 3)) &&
    (φ.vars.all fun v ↦ decide (φ.vars.count v ≤ 3))

lemma isThreeSATThreeSyntax_eq_true_iff (φ : CNF ℕ) :
    isThreeSATThreeSyntax φ = true ↔
      (∀ c ∈ φ, c.length ≤ 3) ∧ (∀ v : ℕ, φ.vars.count v ≤ 3) := by
  simp only [isThreeSATThreeSyntax, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨hw, ho⟩ ↦ ⟨hw, fun v ↦ ?_⟩, fun ⟨hw, ho⟩ ↦ ⟨hw, fun v _ ↦ ho v⟩⟩
  by_cases hv : v ∈ φ.vars
  · exact ho v hv
  · simp [List.count_eq_zero.mpr hv]

/-- Polynomial-time many-one reduction from `ThreeSATThree` to `TwoCouponOptimalStrategy`
(`d = 4`, `p = 1/16`, `k = 80`, `main.tex:1014-1140`). -/
def threeSATThreeToTwoCoupon (φ : CNF ℕ) : TwoCouponPricingInstance :=
  let H := (SAT.toSparseIndependentSet φ).graph
  let n := H.distinctVertices.length
  let m := φ.distinctVars.length + φ.length
  if isThreeSATThreeSyntax φ && decide (m ≤ n) then
    let kH := n - m
    let H' := FourRegularize.fourRegularize H
    let n' := H'.distinctVertices.length
    let M := FourRegularize.totalDeficit H
    let k' := 2 * kH + 4 * M
    let e' := (FourLayerCslib.canonEdges H').length
    ⟨FourLayerCslib.fourLayerCslibGraph H', FourLayerCslib.flSeed, 1, 16,
      (n' - k') * 289201 + 5242880 * e', 1048576⟩
  else
    noTwoCouponInstance

/-- Correctness of `threeSATThreeToTwoCoupon`:
`threeSATThreeToTwoCoupon φ ∈ TwoCouponOptimalStrategy ↔ φ ∈ ThreeSATThree`. -/
theorem threeSATThreeToTwoCoupon_mem_iff (φ : CNF ℕ) :
    threeSATThreeToTwoCoupon φ ∈ TwoCouponOptimalStrategy ↔ φ ∈ ThreeSATThree := by
  classical
  let x := SAT.toSparseIndependentSet φ
  let H := x.graph
  let n := H.distinctVertices.length
  let m := φ.distinctVars.length + φ.length
  have hxm : x.m = m := rfl
  have h3sat : φ ∈ ThreeSATThree ↔ isThreeSATThreeSyntax φ = true ∧ φ ∈ SAT := by
    simp only [ThreeSATThree, Set.mem_ofPred_eq, isThreeSATThreeSyntax_eq_true_iff, mem_SAT]
    tauto
  unfold threeSATThreeToTwoCoupon
  change (if isThreeSATThreeSyntax φ && decide (m ≤ n) then _ else noTwoCouponInstance) ∈
    TwoCouponOptimalStrategy ↔ φ ∈ ThreeSATThree
  by_cases hcond : (isThreeSATThreeSyntax φ && decide (m ≤ n)) = true
  · simp only [hcond, ↓reduceIte]
    obtain ⟨hsyn, hmn⟩ := Bool.and_eq_true_iff.mp hcond
    have hmn' : m ≤ n := decide_eq_true_eq.mp hmn
    obtain ⟨hw, ho⟩ := (isThreeSATThreeSyntax_eq_true_iff φ).mp hsyn
    let kH := n - m
    let H' := FourRegularize.fourRegularize H
    let n' := H'.distinctVertices.length
    let M := FourRegularize.totalDeficit H
    let k' := 2 * kH + 4 * M
    let e' := (FourLayerCslib.canonEdges H').length
    have hdeg4 : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v ≤ 4 :=
      sparseIndependentSet_deg_le_four φ hw ho
    have hreg4 : ∀ v : {u // u ∈ H'.vertices}, H'.induced.degree v = 4 :=
      FourRegularize.fourRegularize_degree_eq_four H hdeg4
    have hcard_H' : Fintype.card {u // u ∈ H'.vertices} = n' := by
      rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
    have hlen_H' : n' = 2 * n + 7 * M := FourRegularize.length_regVertices H
    have hk'_le : k' ≤ n' := by omega
    have hvc_eq : minVertexCoverCard H'.induced = 2 * H.vertexCoverNum + 4 * M := by
      rw [← graph_vertexCoverNum_eq_minVertexCoverCard H']
      exact FourRegularize.fourRegularize_vertexCoverNum H
    have hvc_le : minVertexCoverCard H'.induced ≤ n' := by
      rw [← hcard_H']
      exact minVertexCoverCard_le_card H'.induced
    have he'_eq : H'.induced.edgeFinset.card = e' :=
      (FourLayerCslib.length_canonEdges_eq_card_edgeFinset H').symm
    have hs_mem : FourLayerCslib.flSeed ∈ (FourLayerCslib.fourLayerCslibGraph H').vertices :=
      FourLayerCslib.flSeed_mem_vertices H'
    have hp0 : (0 : ℝ) < ((1 : ℕ) : ℝ) / ((16 : ℕ) : ℝ) := by norm_num
    have hp1 : ((1 : ℕ) : ℝ) / ((16 : ℕ) : ℝ) < 1 := by norm_num
    have hopt_eq :
        optNonAdaptiveRevenue
            (icmBuyerModel.{0} (twoCouponCostFn (((1 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) hp0 hp1))
            (FourLayerCslib.fourLayerCslibGraph H').induced {⟨FourLayerCslib.flSeed, hs_mem⟩} =
          (((n' - minVertexCoverCard H'.induced : ℕ) : ℝ) * 289201 +
            5242880 * (e' : ℝ)) / 1048576 := by
      let iso := FourLayerCslib.fourLayerIso H'
      have hS_map : ({FourLayerVertex.seed} : Finset (FourLayerVertex H'.induced 80)) =
          ({⟨FourLayerCslib.flSeed, hs_mem⟩} :
            Finset {u // u ∈ (FourLayerCslib.fourLayerCslibGraph H').vertices}).map
              iso.toEquiv.toEmbedding := by
        ext v; simp [iso, FourLayerCslib.fourLayerIso_seed]
      rw [optNonAdaptiveRevenue_icm_eq_of_iso _ iso _ _ hS_map]
      have h4 := fourLayer_optNonAdaptiveRevenue_eq (G' := H'.induced) (d := 4) (by omega) hreg4
      dsimp only at h4
      have hpeq : (((1 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) = 1 / (4 * ((4 : ℕ) : ℝ)) := by norm_num
      have hcost : twoCouponCostFn (((1 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) hp0 hp1 =
          twoCouponCostFn (1 / (4 * ((4 : ℕ) : ℝ))) (by positivity)
            (by rw [div_lt_one (by positivity)]; norm_num) := by
        congr 1
      rw [hcost, h4, hcard_H', he'_eq]
      norm_num
      ring
    -- Reduce `TwoCouponOptimalStrategy` membership to `H.vertexCoverNum ≤ kH`.
    have hmem_iff_vc :
        (⟨FourLayerCslib.fourLayerCslibGraph H', FourLayerCslib.flSeed, 1, 16,
            (n' - k') * 289201 + 5242880 * e', 1048576⟩ : TwoCouponPricingInstance) ∈
          TwoCouponOptimalStrategy ↔ H.vertexCoverNum ≤ kH := by
      simp only [TwoCouponOptimalStrategy, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, _, _, hle⟩
        rw [hopt_eq] at hle
        have hle' : ((n' - k' : ℕ) : ℝ) ≤ ((n' - minVertexCoverCard H'.induced : ℕ) : ℝ) := by
          push_cast at hle
          linarith
        have hnat : n' - k' ≤ n' - minVertexCoverCard H'.induced := Nat.cast_le.mp hle'
        omega
      · intro hvc
        refine ⟨hs_mem, hp0, hp1, by omega, ?_⟩
        rw [hopt_eq]
        have hnat : n' - k' ≤ n' - minVertexCoverCard H'.induced := by omega
        have hle' : ((n' - k' : ℕ) : ℝ) ≤ ((n' - minVertexCoverCard H'.induced : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        push_cast
        linarith
    rw [hmem_iff_vc, h3sat]
    simp only [hsyn, true_and]
    rw [← SAT.toSparseIndependentSet_mem_iff φ, ← IndependentSet.toVertexCover_mem_iff x]
    have htoVC : IndependentSet.toVertexCover x = ⟨H, kH⟩ := by
      have hmn_x : m ≤ x.graph.distinctVertices.length := hmn'
      simp only [IndependentSet.toVertexCover, ← Graph.length_distinctVertices, hxm, hmn_x,
        ↓reduceIte]
      rfl
    rw [htoVC]
    constructor
    · intro hle
      obtain ⟨S, hSV, hScov, hScard⟩ :=
        mem_VertexCover_iff.mp (Graph.vertexCoverNum_mem_VertexCover H)
      dsimp only at hScard
      exact mem_VertexCover_iff_exists_card_le_mk.mpr
        ⟨by rw [← Graph.length_distinctVertices]; omega, S, hSV, hScov, hScard.le.trans hle⟩
    · exact Graph.vertexCoverNum_le_of_mem_VertexCover
  · have hcf : (isThreeSATThreeSyntax φ && decide (m ≤ n)) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; exact (noTwoCouponInstance_notMem h).elim
    · intro hφ
      obtain ⟨hsyn, hsat⟩ := h3sat.mp hφ
      have hind : x ∈ IndependentSet := (SAT.toSparseIndependentSet_mem_iff φ).mpr hsat
      obtain ⟨S, hSV, _, hScard⟩ := mem_IndependentSet_iff.mp hind
      have hm_le : m ≤ n := by
        rw [← hxm, ← hScard, show n = H.vertices.toFinset.card from Graph.length_distinctVertices H]
        exact Finset.card_le_card fun v hv ↦ List.mem_toFinset.mpr (hSV v hv)
      exact (hcond (by simp [hsyn, hm_le])).elim

/-- `isThreeSATThreeSyntax` is computable in polynomial time. -/
theorem computableInPolyTime_isThreeSATThreeSyntax :
    ComputableInPolyTime isThreeSATThreeSyntax encCNF encBool := by
  unfold isThreeSATThreeSyntax
  fun_prop

/-- `threeSATThreeToTwoCoupon` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATThreeToTwoCoupon :
    ComputableInPolyTime threeSATThreeToTwoCoupon encCNF encTwoCouponPricingInstance := by
  unfold threeSATThreeToTwoCoupon
  have hH : ComputableInPolyTime (fun φ : CNF ℕ ↦ (SAT.toSparseIndependentSet φ).graph)
      encCNF encGraph :=
    encIndependentSetInstance_graph_polyTime SAT.computableInPolyTime_toSparseIndependentSet
  have hn : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (SAT.toSparseIndependentSet φ).graph.distinctVertices.length)
      encCNF encUnary :=
    ((length_list encNat).comp' Graph.computableInPolyTime_distinctVertices).comp' hH
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length + φ.length)
      encCNF encUnary := by
    have hdv : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
      (length_list encNat).comp' (CNF.computableInPolyTime_distinctVars encNat)
    have hl : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
      length_list (encList (encPair encNat encBool))
    exact unary_add' hdv hl
  have hle_mn : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ decide (φ.distinctVars.length + φ.length ≤
        (SAT.toSparseIndependentSet φ).graph.distinctVertices.length))
      encCNF encBool := by fun_prop
  have hcond : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ isThreeSATThreeSyntax φ &&
        decide (φ.distinctVars.length + φ.length ≤
          (SAT.toSparseIndependentSet φ).graph.distinctVertices.length))
      encCNF encBool :=
    bool_and' computableInPolyTime_isThreeSATThreeSyntax hle_mn
  have hH' : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ FourRegularize.fourRegularize (SAT.toSparseIndependentSet φ).graph)
      encCNF encGraph :=
    FourRegularize.computableInPolyTime_fourRegularize.comp' hH
  have hn' : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        (FourRegularize.fourRegularize
          (SAT.toSparseIndependentSet φ).graph).distinctVertices.length)
      encCNF encUnary :=
    ((length_list encNat).comp' Graph.computableInPolyTime_distinctVertices).comp' hH'
  have hM : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ FourRegularize.totalDeficit (SAT.toSparseIndependentSet φ).graph)
      encCNF encUnary :=
    FourRegularize.computableInPolyTime_totalDeficit.comp' hH
  have hkH : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (SAT.toSparseIndependentSet φ).graph.distinctVertices.length -
        (φ.distinctVars.length + φ.length))
      encCNF encUnary :=
    unary_sub' hn hm
  have hk' : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        2 * ((SAT.toSparseIndependentSet φ).graph.distinctVertices.length -
          (φ.distinctVars.length + φ.length)) +
        4 * FourRegularize.totalDeficit (SAT.toSparseIndependentSet φ).graph)
      encCNF encUnary :=
    unary_add' (unary_mul' (const 2) hkH) (unary_mul' (const 4) hM)
  have he' : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        (FourLayerCslib.canonEdges
          (FourRegularize.fourRegularize (SAT.toSparseIndependentSet φ).graph)).length)
      encCNF encUnary :=
    ((length_list (encPair encUnary encUnary)).comp'
      FourLayerCslib.computableInPolyTime_canonEdges).comp' hH'
  have hG4 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        FourLayerCslib.fourLayerCslibGraph
          (FourRegularize.fourRegularize (SAT.toSparseIndependentSet φ).graph))
      encCNF encGraph :=
    FourLayerCslib.computableInPolyTime_fourLayerCslibGraph.comp' hH'
  have htarget : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        ((FourRegularize.fourRegularize
          (SAT.toSparseIndependentSet φ).graph).distinctVertices.length -
          (2 * ((SAT.toSparseIndependentSet φ).graph.distinctVertices.length -
            (φ.distinctVars.length + φ.length)) +
          4 * FourRegularize.totalDeficit (SAT.toSparseIndependentSet φ).graph)) * 289201 +
        5242880 * (FourLayerCslib.canonEdges
          (FourRegularize.fourRegularize (SAT.toSparseIndependentSet φ).graph)).length)
      encCNF encNat :=
    unary_to_binary.comp'
      (unary_add' (unary_mul' (unary_sub' hn' hk') (const 289201))
        (unary_mul' (const 5242880) he'))
  have hyes : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let H := (SAT.toSparseIndependentSet φ).graph
        let n := H.distinctVertices.length
        let m := φ.distinctVars.length + φ.length
        let kH := n - m
        let H' := FourRegularize.fourRegularize H
        let n' := H'.distinctVertices.length
        let M := FourRegularize.totalDeficit H
        let k' := 2 * kH + 4 * M
        let e' := (FourLayerCslib.canonEdges H').length
        (⟨FourLayerCslib.fourLayerCslibGraph H', FourLayerCslib.flSeed, 1, 16,
          (n' - k') * 289201 + 5242880 * e', 1048576⟩ : TwoCouponPricingInstance))
      encCNF encTwoCouponPricingInstance :=
    encTwoCouponPricingInstance_mk_polyTime hG4 (const FourLayerCslib.flSeed)
      (const 1) (const 16) htarget (const 1048576)
  exact ite' hcond hyes (const noTwoCouponInstance)

/-- **Theorem 2** (`\label{lem:twocoupon}`, `main.tex:1138-1140`): finding an optimal non-adaptive
pricing strategy in the two-coupon Independent Cascade Model is NP-hard under polynomial-time
many-one reductions. -/
theorem twoCouponOptimalStrategy_npHard :
    NPHard encTwoCouponPricingInstance TwoCouponOptimalStrategy :=
  ThreeSATThree_npHard.trans
    ⟨threeSATThreeToTwoCoupon, computableInPolyTime_threeSATThreeToTwoCoupon,
      fun φ ↦ (threeSATThreeToTwoCoupon_mem_iff φ).symm⟩

end Papers.arxiv_0902_3485
